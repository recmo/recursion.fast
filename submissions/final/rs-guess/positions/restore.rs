impl Claim {
    pub(super) fn restore(&self,point:&[F],value:F,f:&mut Row,back:Option<Row>)->Option<()> {
        let w=eq(&point[15..]);
        let fold=|table:&[Row]|->Row {
            std::array::from_fn(|i|w.iter().zip(table).map(|(&s,t)|s*t[i]).sum())
        };
        let a=fold(&self.weights);
        let mut p=EMPTY;
        columns::<false>(f,f,&a,&a,&mut p);
        if let Some(b)=back {
            let u=fold(&self.back);
            columns::<true>(&b,&b,&u,&u,&mut p);
        }
        let den=a[0]+a[3]*(O+f[4])+a[4]*f[1];
        if den==Z {return None;}
        f[0]=(value+p[0])*den.inv();
        Some(())
    }
}
