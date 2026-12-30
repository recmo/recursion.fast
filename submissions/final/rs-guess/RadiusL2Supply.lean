import RadiusL2BandSum

namespace RadiusL2.Numeric
open Finset
open scoped Classical
noncomputable section

def Wins {α : Type} (T : α → Trial) (cap N z : ℝ) :=
  ∃ (B : Band) (U : Finset α),
    (B.fee = 0 ∨ (B.cap = cap ∧ cap = 2)) ∧ B.l ≤ z ∧ z ≤ B.h ∧
    B.valid (blend U (fun i => (T i).payoff)) ∧ ∀ i ∈ U, (T i).N ≤ N ∧ (T i).active z

theorem Wins.lift {α β : Type} {T : α → Trial} {R : β → Trial} {cap N z : ℝ}
    (h : Wins T cap N z) (f : α ↪ β) (eq : ∀ i, R (f i) = T i) : Wins R cap N z := by
  obtain ⟨B,U,fee,l,u,ok,a⟩ := h
  refine ⟨B,U.map f,fee,l,u,?_,?_⟩
  · have e : blend (U.map f) (fun i => (R i).payoff) = blend U (fun i => (T i).payoff) := by
      funext y p
      simp only [blend,sum_map,eq]
    rwa [e]
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
  rw [eq]
  exact a i hi

def Supply (count : ℕ) (need : ℝ → ℝ → ℝ → Prop) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (T : α → Trial), Fintype.card α = count ∧
    (∀ i, Priced (T i)) ∧ ∀ c n z, need c n z → Wins T c n z

theorem Supply.add {m n : ℕ} {a b c : ℝ → ℝ → ℝ → Prop} (ha : Supply m a)
    (hb : Supply n b) (cut : ∀ x y z, c x y z → a x y z ∨ b x y z) : Supply (m+n) c := by
  obtain ⟨α,fa,T,ta,pa,wa⟩ := ha
  obtain ⟨β,fb,R,rb,pb,wb⟩ := hb
  refine ⟨α ⊕ β,inferInstance,Sum.elim T R,by rw [Fintype.card_sum,ta,rb],?_,?_⟩
  · rintro (i|i)
    · exact pa i
    exact pb i
  intro x y z h
  rcases cut x y z h with l|r
  · exact (wa x y z l).lift ⟨Sum.inl,Sum.inl_injective⟩ (fun _ => rfl)
  exact (wb x y z r).lift ⟨Sum.inr,Sum.inr_injective⟩ (fun _ => rfl)

def Segment (cap N l h count : ℕ) :=
  Supply count (fun c n z => c = cap ∧ n = N ∧ point l ≤ z ∧ z ≤ point h)

theorem Segment.join {cap N l m h a b : ℕ} (u : Segment cap N l m a) (v : Segment cap N m h b) :
    Segment cap N l h (a+b) := by
  apply Supply.add u v
  rintro c n z ⟨hc,hn,lo,hi⟩
  rcases le_total z (point m) with r|r
  · exact .inl ⟨hc,hn,lo,r⟩
  exact .inr ⟨hc,hn,r,hi⟩

theorem Sheet.segment {s : Sheet} (done : s.Done) (cap : ℕ) (fee : s.fee = 0 ∨ cap = 2)
    (lt : s.l < s.h) : Segment cap s.N s.l s.h s.terms.length := by
  obtain ⟨T,B,ht,bl,bh,bc,bf,ok⟩ := Sheet.complete done lt
  refine ⟨Fin s.terms.length,inferInstance,T,Fintype.card_fin _,fun i => (ht i).1,?_⟩
  rintro c n z ⟨rfl,rfl,lo,hi⟩
  refine ⟨B,univ,?_,bl.trans_le lo,hi.trans_eq bh.symm,ok,fun i _ =>
    ⟨(ht i).2.1.le,(ht i).2.2.1 z lo hi⟩⟩
  rcases fee with f|rfl
  · exact .inl (by rw [bf,f,Nat.cast_zero])
  exact .inr (by norm_num [bc])

end
end RadiusL2.Numeric
