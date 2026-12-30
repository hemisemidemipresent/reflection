import ReflectionOCF.LowerBound.WellOrdering.TransfiniteInduction

/-! # Inside `KP + Π_N`-reflection all terms of height `n` are built from `W`, and `<` on them is well-founded -/
namespace ROCF.Ln
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

section
variable {M : Type} {E : M → M → Prop} {T : M} {R : Rl M} {L n : ℕ} (H : ModelKPRef E 3) (D : DR E R) (F : Fc E T R L n)
include H D F
/-- Critical parts of elements of `W` are in `W`. -/
theorem W_cr {v : M} (vv : R.V v) : ∀ c, E c T → Wc E T R c → leR R v c → ∀ d, R.Cr v c d → Wc E T R d := by
  haveI := H.nonempty
  refine F.ind (fun c => Wc E T R c → leR R v c → ∀ d, R.Cr v c d → Wc E T R d) (Dq.imp (dW H D F) (Dq.imp (Dq.any (D.ele (by vr) (by vr)))
    (Dq.all (R := fun (q : Unit × M) d => R.Cr v q.2 d → Wc E T R d) (Dq.imp (Dq.any (D.eCr (by vr) (by vr) (by vr))) (Dq.a1 (dW H D F) (by vr))))))
    fun c cT ih hc hle d hd => ?_
  obtain ⟨d', h1, h2⟩ := F.cr9 (ib_v H D F hc) hle hd
  have hd' := (ib_G H D F hc).1.1 d' (F.VT (F.KV h1).2.1) h1
  rcases h2 with ⟨rfl, _⟩ | ⟨h2, h3⟩
  · exact hd'
  · exact ih d' (F.VT (F.KV h1).2.1) (F.KV h1).2.2.2 hd' h2 d h3
theorem W_K {v : M} (vv : R.V v) (hc : ∀ c, R.ar v c → Wc E T R c) : ∀ d, R.K v d → Wc E T R d := fun d hd => by
  obtain ⟨c, h1, h2⟩ := F.Kar hd
  rcases h2 with rfl | ⟨h2, h3⟩
  · exact hc c h1
  · exact W_cr H D F vv c (F.VT (F.arV h1).2.1) (hc c h1) h2 d h3
/-- Collapses below a critical part. -/
theorem W_bt {v δ s : M} (hK : ∀ d, R.K v d → Wc E T R d) (h1 : R.K v δ) (h2 : leR R s δ) (hB : R.Bt v s) (hs : ∀ d, R.K s d → Wc E T R d) : Wc E T R s := by
  have hδ := hK δ h1
  rcases h2 with rfl | h2
  · exact hδ
  · obtain ⟨_, vδ, h3, _⟩ := F.KV h1
    exact (ib_G H D F hδ).1.2 s (F.VT (F.Bt1 hB).2.1) (F.BtT hB h2 (Or.inr h3) vδ) fun d _ hd => hs d hd
variable (hL : 1 ≤ L) (HN : ModelKPRef E (L + 2))
include hL HN
theorem W_Nx {v : M} (h : R.Nx v) (hc : ∀ c, R.ar v c → Wc E T R c) : Wc E T R v := by
  have vv := F.NxV h
  have hK := W_K H D F vv hc
  refine g_sub H D F hL HN vv hK (fun s hB hs => ?_) fun a ha => absurd ha (F.stN h)
  obtain ⟨δ, h1, h2⟩ := F.NxB h hB
  exact W_bt H D F hK h1 h2 hB hs

/-- **Main step**: a term is in `W` if the collapses in its arguments are. By induction on the stage, then on the degree. -/
theorem main : ∀ a, Uc E T R n a → ∀ v, R.st v a → (∀ c, R.ar v c → Wc E T R c) → Wc E T R v := by
  haveI := H.nonempty
  have dw := dW H D F
  have dar : ∀ {Γ : Type} [Ctx M Γ] {f : Γ → M}, Vr f → Dq E false fun γ => ∀ c, R.ar (f γ) c → Wc E T R c := fun hf =>
    Dq.a1 (R := fun v => ∀ c, R.ar v c → Wc E T R c) (Dq.all (R := fun (q : Unit × M) c => R.ar q.2 c → Wc E T R c) (Dq.imp (Dq.any (D.ear (by vr) (by vr))) (Dq.a1 dw (by vr)))) hf
  refine ti_Uc H D F _ ?_ fun a ha MIH => ?_
  · exact Dq.all (R := fun (q : Unit × M) v => R.st v q.2 → (∀ c, R.ar v c → Wc E T R c) → Wc E T R v)
      (Dq.imp (Dq.any (D.est (by vr) (by vr))) (Dq.imp (dar (by vr)) (Dq.a1 dw (by vr))))
  -- a collapse with arguments in `W` and stage `< a`
  have mih : ∀ c, R.V c → (∀ e, R.st c e → R.lt e a) → (∀ c', R.ar c c' → Wc E T R c') → Wc E T R c := by
    intro c vc he hac
    rcases F.stE vc with h | ⟨e, h⟩
    · exact W_Nx H D F hL HN h hac
    · obtain ⟨_, eT, hBe, hCe⟩ := F.stB h
      exact MIH e ⟨eT, hBe, fun d hd => hac d (hCe d hd)⟩ (he e h) c h hac
  -- induction on the degree
  suffices h : ∀ ν, Uc E T R n ν → ∀ v, R.st v a → R.dg v ν → (∀ c, R.ar v c → Wc E T R c) → Wc E T R v by
    intro v hv hc
    obtain ⟨ν, νT, hν⟩ := F.dgE (F.stB hv).1
    exact h ν ⟨νT, (F.dgB hν).2.1, fun d hd => hc d ((F.dgB hν).2.2 d hd)⟩ v hv hν hc
  refine ti_Uc H D F _ ?_ fun ν hν SIH v hv hdg hc => ?_
  · exact Dq.all (R := fun (q : Unit × M) v => R.st v a → R.dg v q.2 → (∀ c, R.ar v c → Wc E T R c) → Wc E T R v)
      (Dq.imp (Dq.any (D.est (by vr) (by vr))) (Dq.imp (Dq.any (D.edg (by vr) (by vr))) (Dq.imp (dar (by vr)) (Dq.a1 dw (by vr)))))
  have vv := (F.stB hv).1
  have hKv := W_K H D F vv hc
  refine g_sub H D F hL HN vv hKv (fun s hB hK => ?_) fun a' ha' P hP hpr => ?_
  · obtain ⟨_, vs, hlt⟩ := F.Bt1 hB
    -- the collapses in the arguments of `s`, if the stage of `s` is at most `a`
    have args : (∀ b, R.st s b → leR R b a) → ∀ c, R.ar s c → Wc E T R c := by
      intro hba
      have h1 : ∀ c, E c T → R.Sc s c → Wc E T R c := by
        refine F.ind (fun c => R.Sc s c → Wc E T R c) (Dq.imp (Dq.any (D.eSc (by vr) (by vr))) dw) fun c cT ih hS => ?_
        obtain ⟨vc, h2⟩ := F.sc3 hS
        obtain ⟨b, hb⟩ : ∃ b, R.st s b := by
          rcases F.stE vs with h | h
          · exact absurd hS (F.scN h)
          · exact h
        refine mih c vc (fun e he => ?_) fun c' h3 => ?_
        · have h4 := h2 b e hb he
          exact (hba b hb).elim (fun h => h ▸ h4) fun h => F.tr h4 h
        · rcases F.sc2 hS h3 with h4 | h4
          · exact hK c' h4
          · exact ih c' (F.VT (F.arV h3).2.1) (F.arV h3).2.2 h4
      intro c hcs
      rcases F.sc1 hcs with h2 | h2
      · exact hK c h2
      · exact h1 c (F.VT (F.arV hcs).2.1) h2
    rcases F.stE vs with h | ⟨b, hb⟩
    · exact W_Nx H D F hL HN h fun c h1 => hK c (F.NxK h h1)
    rcases F.tri hB hv hb with h1 | ⟨rfl, ξ, ν', hξ, hν', h1⟩ | ⟨δ, h1, h2⟩
    · exact mih s vs (fun e he => F.st1 hb he ▸ h1) (args fun b' hb' => Or.inr (F.st1 hb hb' ▸ h1))
    · obtain rfl := F.dg1 hdg hν'
      have ha' := args fun b' hb' => Or.inl (F.st1 hb' hb)
      exact SIH ξ ⟨(F.dgB hξ).1, (F.dgB hξ).2.1, fun d hd => ha' d ((F.dgB hξ).2.2 d hd)⟩ h1 s hb hξ ha'
    · exact W_bt H D F hKv h1 h2 hB hK
  · -- transfinite induction over `v`, up to the stage of `v`
    obtain rfl := F.st1 hv ha'
    have h0 : ∀ c, E c T → leR R c a → Cc E T R (IB E T R fun _ => True) v c → Uc E T R n c := by
      intro c cT hca hC
      refine ⟨cT, hca.elim (fun h => h ▸ ha.2.1) fun h => F.BdD ha.2.1 h, fun d hd => ?_⟩
      have h1 : ∀ d, E d T → R.Sb v c d → Wc E T R d := by
        refine F.ind (fun d => R.Sb v c d → Wc E T R d) (Dq.imp (Dq.any (D.eSb (by vr) (by vr) (by vr))) dw) fun d dT ih hS => ?_
        refine mih d (F.sbV hS).1 (fun e he => ?_) fun e he => ?_
        · have h4 := F.sbH hC.1 hS he
          exact hca.elim (fun h => h ▸ h4) fun h => F.tr h4 h
        · have ve := (F.arV he).2.1
          rcases F.tot (F.VT ve) (F.VT vv) with h | h | h
          · exact hC.2 e (F.VT ve) ((F.sbA hS he).1 h)
          · exact ih e (F.VT ve) (F.arV he).2.2 ((F.sbA hS he).2 (Or.inl h.symm))
          · exact ih e (F.VT ve) (F.arV he).2.2 ((F.sbA hS he).2 (Or.inr h))
      have vd := (F.CmV hd).2
      rcases F.tot (F.VT vd) (F.VT vv) with h | h | h
      · exact hC.2 d (F.VT vd) ((F.sbC vv hd).1 h)
      · exact h1 d (F.VT vd) ((F.sbC vv hd).2 (Or.inl h.symm))
      · exact h1 d (F.VT vd) ((F.sbC vv hd).2 (Or.inr h))
    have dC : Dq E false fun q : Unit × M => Cc E T R (IB E T R fun _ => True) v q.2 := by
      refine Dq.and (Dq.any (D.eHs (by vr) (by vr))) (Dq.all (Dq.imp (Dq.any (by dx [])) (Dq.imp (Dq.any (D.eCr (by vr) (by vr) (by vr))) (Dq.a1 dw (by vr)))))
    intro c cT hca hC
    refine ti_Uc H D F (fun c => leR R c a → Cc E T R (IB E T R fun _ => True) v c → P c) (Dq.imp (Dq.any (D.ele (by vr) (by vr))) (Dq.imp dC hP)) (fun x hx ih hxa hxC => ?_)
      c (h0 c cT hca hC) hca hC
    refine hpr x hx.1 hxa hxC fun c' cT' hC' hlt => ?_
    have h3 : leR R c' a := Or.inr (hxa.elim (fun h => h ▸ hlt) fun h => F.tr hlt h)
    exact ih c' (h0 c' cT' h3 hC') hlt h3 hC'
/-- **All collapses are in `W`.** -/
theorem all_W : ∀ v, E v T → R.V v → Wc E T R v := by
  haveI := H.nonempty
  refine F.ind (fun v => R.V v → Wc E T R v) (Dq.imp (Dq.any (D.eV (by vr))) (dW H D F)) fun v vT ih vv => ?_
  have hc : ∀ c, R.ar v c → Wc E T R c := fun c hc => ih c (F.VT (F.arV hc).2.1) (F.arV hc).2.2 (F.arV hc).2.1
  rcases F.stE vv with h | ⟨a, ha⟩
  · exact W_Nx H D F hL HN h hc
  · obtain ⟨_, aT, hB, hC⟩ := F.stB ha
    exact main H D F hL HN a ⟨aT, hB, fun d hd => hc d (hC d hd)⟩ v ha hc
/-- **Transfinite induction on `T`**: every nonempty set of terms of height `n` has a least element. -/
theorem least {s : M} (hs : ∃ y, E y s) (hsT : ∀ y, E y s → E y T ∧ R.Bd n y) : ∃ m, E m s ∧ ∀ y, E y s → ¬ R.lt y m := by
  haveI := H.nonempty
  by_contra h
  push_neg at h
  obtain ⟨y, hy⟩ := hs
  have hU : ∀ y, E y s → Uc E T R n y := fun y hy => ⟨(hsT y hy).1, (hsT y hy).2, fun d hd => all_W H D F hL HN d (F.VT (F.CmV hd).2) (F.CmV hd).2⟩
  refine ti_Uc H D F (fun x => ¬ E x s) (by dx []) (fun x hx ih hxs => ?_) y (hU y hy) hy
  obtain ⟨z, hz, hlt⟩ := h x hxs
  exact ih z (hU z hz) hlt hz
end
end ROCF.Ln
