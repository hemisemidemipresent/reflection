import ReflectionOCF.Single.Upper.Use

/-!
# Inside `KP + Π_N`-reflection all values are in distinguished sets

`Wc`: the class `W` of elements of distinguished sets. `Wh`: the values whose roots are in `W`; induction holds along `Wh` (`ti_Wh`). `g_sub`: `𝒢(W) ⊆ W`. `main`: `v ∈ W` if the critical parts of `v` are, by induction
on the largest coefficient of the first argument of `v`, then on the first argument. `least`: every nonempty set of values has a least element.
-/
namespace ROCF.Sw
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

section
variable {M : Type} {E : M → M → Prop} {T : M} {R : Rl M} {n : ℕ} (H : ModelKPRef E 3) (D : DR E R) (F : Fc E T R n)
/-- `W`: the elements of distinguished sets. -/
abbrev Wc (E : M → M → Prop) (T : M) (R : Rl M) (t : M) : Prop := IB E T R (fun _ => True) t
/-- Values whose roots are in `W`. -/
def Wh (E : M → M → Prop) (T : M) (R : Rl M) (a : M) : Prop := R.Tm a ∧ ∀ r, R.Rt a r → Wc E T R r
include H D
theorem dW : Dq E false fun q : Unit × M => Wc E T R q.2 := by
  haveI := H.nonempty
  exact LV.dq (R := fun B (q : Unit × M) => IB E T R B q.2) (D.lIB (by vz))
theorem dWh : Dq E false fun q : Unit × M => Wh E T R q.2 := by
  haveI := H.nonempty
  exact Dq.and (Dq.any (D.eTm (by vz))) (Dq.all (R := fun (q : Unit × M) r => R.Rt q.2 r → Wc E T R r) (Dq.imp (Dq.any (D.eRt (by vz) (by vz))) (Dq.a1 (dW H D) (by vz))))
include F
theorem ti_W : TIs E R (Wc E T R) := by
  haveI := H.nonempty
  intro P hP hp x hx
  obtain ⟨Y, _, k, _, h1, h2⟩ := hx
  obtain ⟨_, ⟨g, _, hg⟩, _⟩ := h1.1 x h2
  exact wr_ti H hg.1 hP (fun y hy ih => hp y ⟨Y, trivial, k, trivial, h1, hy⟩ fun z hz hlt => ih z ((ib_Y H D F trivial trivial h1 hy (Or.inr hlt)).1 hz) hlt) hg
/-- Induction along the values with roots in `W`. -/
theorem ti_Wh : TIs E R (Wh E T R) := by
  haveI := H.nonempty
  intro P hP hp
  have dwh := dWh (T := T) H D
  have dP : ∀ {Γ : Type} [Ctx M Γ] {f : Γ → M}, Vr f → Dq E false fun γ => Pl R P (Wh E T R) (f γ) := fun hf => dPl H D hP dwh hf
  -- values below `r`, if values in `W` below `r` are done
  have low : ∀ B : M → Prop, (Dq E false fun q : Unit × M => B q.2) → (∀ c c', B c → R.lt c' c → B c') → (∀ c, B c → Wc E T R c → Pl R P (Wh E T R) c) →
      ∀ c, E c T → B c → Wh E T R c → Pl R P (Wh E T R) c := by
    intro B dB hB1 hB2
    refine F.ind (fun c => B c → Wh E T R c → Pl R P (Wh E T R) c) (Dq.imp dB (Dq.imp dwh (dP (by vz)))) fun c cT ih hBc hc => ?_
    rcases F.tmC hc.1 with rfl | vc | ⟨c', h1, h2, h3, h4, h5⟩
    · intro w hw hle
      rcases hle with rfl | hle
      · exact hp _ hw fun y _ hlt => absurd hlt F.z0l
      · exact absurd hle F.z0l
    · exact hB2 c hBc (hc.2 c (F.tmV vc).2)
    · have hc' : Wh E T R c' := ⟨h1, fun r hr => hc.2 r (h4 r hr)⟩
      have g := ih c' (F.ObT (F.tmO h1)) h2 (hB1 c c' hBc h3) hc'
      intro w hw hle
      rcases hle with rfl | hle
      · exact hp w hw fun y hy hlt => g y hy (h5 y hlt)
      · exact g w hw (h5 w hle)
  have onW : ∀ r, Wc E T R r → Pl R P (Wh E T R) r := by
    refine ti_W H D F (fun r => Pl R P (Wh E T R) r) (dP (by vz)) fun r hr ih => ?_
    have lt : ∀ w, Wh E T R w → R.lt w r → P w := fun w hw hlt =>
      low (fun c => R.lt c r) (Dq.any (D.elt (by vz) (by vz))) (fun c c' h h' => F.tr h' h) (fun c hc hcW => ih c hcW hc) w (F.ObT (F.tmO hw.1)) hlt hw w hw (Or.inl rfl)
    intro w hw hle
    rcases hle with rfl | hle
    · exact hp w hw fun y hy hlt => lt y hy hlt
    · exact lt w hw hle
  exact fun x hx => low (fun _ => True) ((Dq.eq (b := false) (Ctx.c T) (Ctx.c T)).cg fun _ => ⟨fun _ => trivial, fun _ => rfl⟩) (fun _ _ _ _ => trivial) (fun c _ hc => onW c hc)
    x (F.ObT (F.tmO hx.1)) trivial hx x hx (Or.inl rfl)

section
variable (hn : 1 ≤ n) (HN : ModelKPRef E (n + 3))
include hn HN
/-- **`𝒢(W) ⊆ W`** for `v` such that induction holds along the values up to the stage of `v` that are built from `W`. -/
theorem g_sub {v a : M} (ha : R.st v a) (hG' : Gg E T R (Wc E T R) v) (hTI : TIs E R (AQ E T R (fun _ => True) a)) : Wc E T R v := by
  haveI := H.nonempty
  have h0 := neV H D (T := T) (R := R)
  have hK := hG'.1
  obtain ⟨vv, Ta, _⟩ := F.stB ha
  have hG := (gg_iff H D F h0).2 ⟨vv, hG'⟩
  have hac := st_cx H D F h0 hK ha
  by_contra hv
  have hW : ∀ d, IB E T R (fun _ => True) d → R.lt d v := fun x hx => by
    by_contra hlt
    have hle : leR R v x := by
      rcases F.tot (F.VO (ib_v H D F hx)) (F.VO vv) with h | h | h
      exacts [absurd h hlt, Or.inl h.symm, Or.inr h]
    obtain ⟨Y, _, k, _, h3, h4⟩ := hx
    have e : ∀ d, R.V d → R.lt d v → (IB E T R (fun _ => True) d ↔ E d Y) := fun d _ hd =>
      ib_Y H D F trivial trivial h3 h4 (Or.inr (lt_le F hd hle))
    have hGY := gg_congr H F e hG'
    refine hv ?_
    rcases hle with rfl | hle
    · exact ⟨Y, trivial, k, trivial, h3, h4⟩
    refine ⟨Y, trivial, k, trivial, h3, (h3.dt H D F).2 v vv ⟨x, h4, hle⟩ hGY ?_⟩
    obtain ⟨S, hS⟩ := sep_dq H (R := fun (_ : Unit) y => Cc E T R (fun d => E d Y) v y) (D.dCc (U := fun x d => E d x) (by dz []) (Ctx.c Y) (Ctx.c v) (by vz)) () T
    have aT := F.ObT (F.tmO Ta)
    have toW : ∀ c, Cc E T R (fun d => E d Y) v c → CX E T R (fun _ => True) c := fun c ⟨θ, _, g1, g2⟩ =>
      (cx_iff H D F h0).2 ⟨θ, g1, fun d hd => ⟨Y, trivial, k, trivial, h3, (g2 d (F.vT (F.crV hd).1) hd).1⟩⟩
    obtain ⟨g, hg⟩ := hTI (fun c => E c S → ∃ g, Wr E R S g c) (by dz [D.dWr]) (fun c hc ih hcS =>
      wr_step H D hcS fun z hz hlt => ih z ⟨Or.inr (lt_le F hlt hc.1), toW z ((hS z).1 hz).2⟩ hlt hz) a ⟨Or.inl rfl, hac⟩
        ((hS a).2 ⟨aT, v, F.vT vv, (F.coA ha).1, fun d dT hd => ⟨hGY.1 d dT ((F.coA ha).2 d hd), (F.crV hd).2⟩⟩)
    exact ⟨a, ha, S, g, hS, hg⟩
  -- reflection on the last exponent
  obtain ⟨α, hα⟩ := F.dgE vv
  obtain ⟨ξ, d1, d2, d3⟩ := F.dlE hα
  obtain ⟨Oξ, Bξ, hco⟩ := dl_cx H D F h0 hK d1 ha
  obtain ⟨k, hk⟩ := F.idE hn (F.dgB hα).2.1 Ta (show R.Bd (n + 1 - 1) α by simpa using (F.dgB hα).2.2)
  obtain ⟨ν', ν'T, h2, h3, h4⟩ := F.rq hn hk d2 (fun c hc => (hco c hc).1) (F.ObT F.z0T) (F.tmO Ta)
  obtain ⟨Q, q1, q2, q3, q4⟩ := refl0 H D F HN ν'T (fun c cT hc => by
      rcases (h4 c).1 hc with h | h | rfl
      exacts [absurd h F.c0, (hco c h).2, hac]) (fun i iT hi => by
      rcases (h3 i).1 hi with h | h
      · obtain ⟨j', h6, h7, ξ', h8, h9, h10⟩ := F.ciT hn h
        obtain ⟨_, g1, _, g2, _⟩ := F.idT (by omega) h8
        exact all_rv H D F HN hTI (n - j') j' (by omega) h7 ξ' ⟨g1, bd_up F g2 (by omega) le_rfl, fun c hc => hco c (h10 c hc)⟩ i h8
      · exact absurd h.1 F.k0) hG
  have hQ0 := q1.ne H D
  have hWQ : ∀ d, IB E T R (fun x => E x Q) d → R.lt d v := fun d hd => hW d (ib_mono (fun _ _ => trivial) hd)
  have hKQ := ((gg_iff H D F hQ0).1 q4).2.1
  have haQ := st_cx H D F hQ0 hKQ ha
  have hAc : Ac E T R Q a := ti_ac H D F hTI (fun c => CX.mono fun _ _ => trivial) haQ
  obtain ⟨a', _, hD⟩ := daV H D (T := T) (R := R) Q trivial
  exact hv (exV H D F Q trivial a' trivial v (F.vT vv) ⟨hQ0, q1.2.1, hD, q4, vdA_of H D F hD vv ((vd_ac H D F hQ0 hWQ).2 ⟨a, ha, hAc⟩), fun γ _ hB hGγ hVγ =>
    use H D F hn Q v ξ a q1 d1 Bξ (dl_cx H D F hQ0 hKQ d1 ha).2.2 Ta haQ hAc (fun i iT hi => q2 i iT ((h3 i).2 (Or.inl hi))) γ hB hGγ (vd_of H D F hVγ)⟩)
/-- **Main step**: `v ∈ W` if the critical parts of `v` are in `W`. -/
theorem main : ∀ a, Wh E T R a → ∀ v, R.st v a → (∀ d, R.K v d → Wc E T R d) → Wc E T R v := by
  haveI := H.nonempty
  have dw := dW (T := T) H D
  have h0 := neV H D (T := T) (R := R)
  have dK : ∀ {Γ : Type} [Ctx M Γ] {f : Γ → M}, Vr f → Dq E false fun γ => ∀ d, R.K (f γ) d → Wc E T R d := fun hf =>
    Dq.a1 (R := fun v => ∀ d, R.K v d → Wc E T R d) (Dq.all (R := fun (q : Unit × M) d => R.K q.2 d → Wc E T R d) (Dq.imp (Dq.any (D.eK (by vz) (by vz))) (Dq.a1 dw (by vz)))) hf
  refine ti_Wh H D F _ ?_ fun a ha MIH => ?_
  · exact Dq.all (R := fun (q : Unit × M) v => R.st v q.2 → (∀ d, R.K v d → Wc E T R d) → Wc E T R v)
      (Dq.imp (Dq.any (D.est (by vz) (by vz))) (Dq.imp (dK (by vz)) (Dq.a1 dw (by vz))))
  -- values `≤ a` that are built from `W` have roots in `W`
  have cl : ∀ c, AQ E T R (fun _ => True) a c → Wh E T R c := by
    rintro c ⟨hca, hc⟩
    obtain ⟨θ, h1, h2⟩ := (cx_iff H D F h0).1 hc
    have hS : ∀ d, E d T → R.Sb θ c d → Wc E T R d := by
      refine F.ind (fun d => R.Sb θ c d → Wc E T R d) (Dq.imp (Dq.any (D.eSb (by vz) (by vz) (by vz))) dw) fun d dT ih hd => ?_
      obtain ⟨e, he⟩ := F.stE (F.sbV hd)
      obtain ⟨_, Te, g1⟩ := F.stB he
      refine MIH e ⟨Te, fun r hr => ?_⟩ (lt_le F (F.sbH h1 hd he) hca) d he fun d' hd' => ?_
      · exact (F.sbR hd he hr).elim (h2 r) (ih r (F.vT (F.rtV hr)) (g1 r hr))
      · exact (F.sbK hd hd').elim (h2 d') (ih d' (F.vT (F.KV hd').2.1) (F.KV hd').2.2.2)
    exact ⟨(F.hsT h1).2, fun r hr => (F.rtN h1 hr).elim (h2 r) (hS r (F.vT (F.rtV hr)))⟩
  have hTI : TIs E R (AQ E T R (fun _ => True) a) := (ti_Wh H D F).sub cl (dAV H D a)
  have inner : ∀ ν, Ex R (AQ E T R (fun _ => True) a) n ν → ∀ v, R.dg v ν → R.st v a → (∀ d, R.K v d → Wc E T R d) → Wc E T R v := by
    refine ti_ex H D F (dAV H D a) hTI n le_rfl _ ?_ fun ν hν SIH v hdg hv hKv => ?_
    · exact Dq.all (R := fun (q : Unit × M) v => R.dg v q.2 → R.st v a → (∀ d, R.K v d → Wc E T R d) → Wc E T R v)
        (Dq.imp (Dq.any (D.edg (by vz) (by vz))) (Dq.imp (Dq.any (D.est (by vz) (by vz))) (Dq.imp (dK (by vz)) (Dq.a1 dw (by vz)))))
    refine g_sub H D F hn HN hv ⟨fun d _ hd => hKv d hd, fun s _ hB hKs' => ?_⟩ hTI
    have hKs : ∀ d, R.K s d → Wc E T R d := fun d hd => hKs' d (F.vT (F.KV hd).2.1) hd
    obtain ⟨vv, vs, hlt⟩ := F.Bt1 hB
    obtain ⟨b, hb⟩ := F.stE vs
    rcases F.tri hB hv hb with h1 | ⟨rfl, ξ, ν', hξ, hν', h1⟩ | ⟨δ, h1, h2⟩
    · exact MIH b (cl b ⟨Or.inr h1, st_cx H D F h0 hKs' hb⟩) h1 s hb hKs
    · obtain rfl := F.dg1 hdg hν'
      exact SIH ξ ⟨(F.dgB hξ).2.1, (F.dgB hξ).2.2, fun c hc => co_cx H D F h0 hKs' hξ hb hc⟩ h1 s hξ hb hKs
    · have hδ := hKv δ h1
      rcases h2 with rfl | h2
      · exact hδ
      · obtain ⟨_, vδ, h3, _⟩ := F.KV h1
        exact (ib_G H D F hδ).1.2 s (F.vT vs) (F.BtT hB h2 (Or.inr h3) vδ) hKs'
  intro v hv hKv
  obtain ⟨ν, hν⟩ := F.dgE (F.stB hv).1
  exact inner ν ⟨(F.dgB hν).2.1, (F.dgB hν).2.2, fun c hc => co_cx H D F h0 (fun d _ hd => hKv d hd) hν hv hc⟩ v hν hv hKv
/-- **All values are in `W`.** -/
theorem all_W : ∀ v, E v T → R.V v → Wc E T R v := by
  haveI := H.nonempty
  refine F.ind (fun v => R.V v → Wc E T R v) (Dq.imp (Dq.any (D.eV (by vz))) (dW H D)) fun v vT ih vv => ?_
  obtain ⟨a, ha⟩ := F.stE vv
  obtain ⟨_, Ta, h1⟩ := F.stB ha
  exact main H D F hn HN a ⟨Ta, fun r hr => ih r (F.vT (F.rtV hr)) (h1 r hr) (F.rtV hr)⟩ v ha fun d hd => ih d (F.vT (F.KV hd).2.1) (F.KV hd).2.2.2 (F.KV hd).2.1
/-- **Transfinite induction**: every nonempty set of values has a least element. -/
theorem least {s : M} (hs : ∃ y, E y s) (hsT : ∀ y, E y s → R.Tm y) : ∃ m, E m s ∧ ∀ y, E y s → ¬ R.lt y m := by
  haveI := H.nonempty
  by_contra h
  push_neg at h
  obtain ⟨y, hy⟩ := hs
  have hU : ∀ y, R.Tm y → Wh E T R y := fun y hy => ⟨hy, fun r hr => all_W H D F hn HN r (F.vT (F.rtV hr)) (F.rtV hr)⟩
  refine ti_Wh H D F (fun x => ¬ E x s) (by dz []) (fun x hx ih hxs => ?_) y (hU y (hsT y hy)) hy
  obtain ⟨z, hz, hlt⟩ := h x hxs
  exact ih z (hU z (hsT z hz)) hlt hz
end
end
end ROCF.Sw
