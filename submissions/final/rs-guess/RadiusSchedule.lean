import RadiusPattern

namespace RadiusShorten
open Finset RadiusHistory.Deletion
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {t : ℕ}

structure Terms where
  d : ℕ
  r : ℕ
  beta : ℕ
  loss : ℕ

def Terms.upper (v : Terms) (R : Rates) :=
  SlotUpper R.p R.slots R.tilt v.d v.r R.width

def Terms.lower (v : Terms) (R : Rates) :=
  SlotLower R.p R.slots R.excess R.tilt v.d v.r R.width v.beta v.loss

def exposed (pat : ι → FirstPair t) (n : ℕ) :=
  univ.filter fun j => ∃ i < n, secondAt (pat j) i

def issue (v : ℕ → Terms) (pat : ι → FirstPair t) (n : ℕ) : Round ι :=
  ⟨(univ.filter fun j => secondAt (pat j) n).toList,fun j => firstAt (pat j) n,
    (v n).d,(v n).r,(v n).beta,(v n).loss⟩

def plan (v : ℕ → Terms) (pat : ι → FirstPair t) : ℕ → List (Round ι)
  | 0 => []
  | n+1 => plan v pat n ++ if n = 0 then [] else [issue v pat n]

variable (v : ℕ → Terms) (pat : ι → FirstPair t)

theorem exposed_zero : exposed pat 0 = ∅ := by ext; simp [exposed]

theorem exposed_one : exposed pat 1 = ∅ := by
  ext j
  have no : ¬ secondAt (pat j) 0 := by
    cases pat j with
    | none => simp [secondAt]
    | some ij =>
      exact fun h => (Nat.ne_of_gt (Nat.zero_lt_of_lt ij.2.isLt)) h
  simp [exposed,no]

theorem mem_issue (n : ℕ) (j : ι) : j ∈ (issue v pat n).fresh ↔ secondAt (pat j) n := by
  simp [issue]

theorem issue_clean (n : ℕ) : (issue v pat n).fresh.Nodup ∧
    ∀ j ∈ (issue v pat n).fresh, j ∉ exposed pat n := by
  refine ⟨Finset.nodup_toList _,?_⟩
  intro j hj he
  rw [mem_issue] at hj
  obtain ⟨i,lt,e⟩ := (mem_filter.mp he).2
  cases h : pat j <;> simp [h,secondAt] at hj e
  omega

theorem exposed_step (n : ℕ) :
    exposed pat n ∪ (issue v pat n).fresh.toFinset = exposed pat (n+1) := by
  ext j
  simp only [mem_union,List.mem_toFinset,mem_issue,exposed,mem_filter,mem_univ,true_and]
  constructor
  · rintro (⟨i,hi,e⟩|e)
    · exact ⟨i,by omega,e⟩
    · exact ⟨n,by omega,e⟩
  · rintro ⟨i,hi,e⟩
    by_cases h : i = n
    · exact Or.inr (h ▸ e)
    · exact Or.inl ⟨i,by omega,e⟩

theorem ready_before (R : Rates) (n : ℕ) (ok : ∀ i < n, 0 < i → (v i).upper R)
    (rest : List (Round ι)) (tail : Ready R (exposed pat n) rest) :
    Ready R ∅ (plan v pat n ++ rest) := by
  induction n generalizing rest with
  | zero => simpa [plan,exposed_zero] using tail
  | succ n ih =>
    rw [plan,List.append_assoc]
    apply ih (fun i hi => ok i (by omega))
    split
    · subst n
      simpa [exposed_zero,exposed_one] using tail
    · rw [List.singleton_append,Ready,exposed_step]
      exact ⟨(issue_clean v pat n).1,(issue_clean v pat n).2,ok n (by omega) (by omega),tail⟩

theorem ready_plan (R : Rates) (ok : ∀ i < t, 0 < i → (v i).upper R) :
    Ready R ∅ (plan v pat t) := by
  simpa using ready_before v pat R t ok [] (by simp [Ready])

variable {pat}

theorem Records.seen {xs : History ι} (h : Records pat xs) (j : ι) :
    j ∈ exposed pat xs.length ↔ 1 < count xs j := by
  simp only [exposed,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨i,lt,e⟩
    exact (fires_bound ((h j i lt).1.mp e)).2
  · intro gt
    obtain ⟨i,hi⟩ := fires_exists gt
    have lt := (fires_bound hi).1
    exact ⟨i,lt,(h j i lt).1.mpr hi⟩

end
end RadiusShorten
#print axioms RadiusShorten.ready_plan
