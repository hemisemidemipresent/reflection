import ReflectionOCF.LowerBound.WellOrdering.ClassW

/-!
# Properties of `W^B`

`base2`: change of the base point. `exV`, `daV`: the conditions `ExB`, `DaB` hold in the universe.
-/
namespace ROCF.Ln
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

section
variable {M : Type} {E : M → M → Prop} {T : M} {R : Rl M} {L n : ℕ} (H : ModelKPRef E 3) (D : DR E R) (F : Fc E T R L n) {B B' : M → Prop}
include H D F

theorem ib_v {t : M} (h : IB E T R B t) : R.V t := by obtain ⟨Y, _, h, _, h1, h2⟩ := h; exact (h1.1 t h2).1
omit H D F in
theorem ib_mono (h : ∀ x, B x → B' x) {t : M} (ht : IB E T R B t) : IB E T R B' t := by
  obtain ⟨Y, h1, k, h2, h3⟩ := ht; exact ⟨Y, h Y h1, k, h k h2, h3⟩
theorem ib_cmp {t x : M} (ht : IB E T R B' t) (hx : IB E T R B x) (h : leR R t x) : IB E T R B t := by
  obtain ⟨Y, h1, k, h2, h3, h4⟩ := hx
  obtain ⟨Y', _, k', _, h5, h6⟩ := ht
  exact ⟨Y, h1, k, h2, h3, cmp H D F (h5.dt H D F) (h3.dt H D F) h6 h4 h⟩
/-- Below an element `x ∈ Y`, `Y` agrees with `W^B`. -/
theorem ib_Y {Y k : M} (hY : B Y) (hk : B k) (h : Ds E T R Y k) {x : M} (hx : E x Y) {d : M} (hd : leR R d x) : IB E T R B d ↔ E d Y := by
  refine ⟨fun h1 => ?_, fun h1 => ⟨Y, hY, k, hk, h, h1⟩⟩
  obtain ⟨Y', _, k', _, h5, h6⟩ := h1
  exact cmp H D F (h5.dt H D F) (h.dt H D F) h6 hx hd
theorem cb_iff (h0 : NE E T R B) {θ c : M} : CB E T R B θ c ↔ ∀ d, R.Cr θ c d → IB E T R B d := by
  constructor
  · rintro ⟨Y, hY, k, hk, h1, h2⟩ d hd; exact ⟨Y, hY, k, hk, h1, h2 d (F.VT (F.crV hd).1) hd⟩
  · intro h
    by_cases h1 : ∃ d, R.Cr θ c d
    · obtain ⟨d0, h1⟩ := h1
      obtain ⟨m, hm, hmax⟩ := F.crM h1
      obtain ⟨Y, hY, k, hk, h1, h2⟩ := h m hm
      exact ⟨Y, hY, k, hk, h1, fun d _ hd => (ib_Y H D F hY hk h1 h2 (hmax d hd)).1 (h d hd)⟩
    · obtain ⟨Y, hY, k, hk, h2⟩ := h0
      exact ⟨Y, hY, k, hk, h2, fun d _ hd => absurd ⟨d, hd⟩ h1⟩
theorem gg_iff (h0 : NE E T R B) {t : M} : GG E T R B t ↔ R.V t ∧ Gg E T R (IB E T R B) t := by
  unfold GG Gg KS
  rw [cb_iff H D F h0]
  refine and_congr_right fun _ => and_congr ⟨fun h d _ hd => h d hd, fun h d hd => h d (F.VT (F.crV hd).1) hd⟩ ?_
  refine forall_congr' fun s => forall_congr' fun sT => forall_congr' fun hB => ?_
  rw [cb_iff H D F h0]
  exact ⟨fun h h1 => h fun d hd => h1 d (F.VT (F.crV hd).1) hd, fun h h1 => h fun d _ hd => h1 d hd⟩
omit D in
theorem vd_tr {U U' : M → Prop} {t : M} (h : ∀ d, R.V d → R.lt d t → (U d ↔ U' d)) (hV : Vd E T R U t) : Vd E T R U' t := by
  rcases hV with h1 | ⟨b, h1, S, g, h2, hg⟩
  · exact Or.inl h1
  · refine Or.inr ⟨b, h1, S, g, fun y => (h2 y).trans (and_congr_right fun _ => ⟨?_, ?_⟩), hg⟩
    exacts [cc_congr H F fun d vd hd => (h d vd hd).1, cc_congr H F fun d vd hd => (h d vd hd).2]
theorem ib_G {t : M} (h : IB E T R B t) : Gg E T R (IB E T R B) t ∧ Vd E T R (IB E T R B) t := by
  obtain ⟨Y, hY, k, hk, h1, h2⟩ := h
  have e : ∀ d, R.V d → R.lt d t → (E d Y ↔ IB E T R B d) := fun d _ hd => (ib_Y H D F hY hk h1 h2 (Or.inr hd)).symm
  obtain ⟨_, _, h3, h4⟩ := (h1.dt H D F).1 t h2
  exact ⟨gg_congr H F e h3, vd_tr H F e h4⟩
theorem ib_reg {t x : M} (hx : IB E T R B x) (h : leR R t x) (vt : R.V t) (hG : Gg E T R (IB E T R B) t) (hV : Vd E T R (IB E T R B) t) : IB E T R B t := by
  rcases h with rfl | h
  · exact hx
  obtain ⟨Y, hY, k, hk, h1, h2⟩ := hx
  have e : ∀ d, R.V d → R.lt d t → (IB E T R B d ↔ E d Y) := fun d _ hd => ib_Y H D F hY hk h1 h2 (Or.inr (F.tr hd h))
  exact ⟨Y, hY, k, hk, h1, (h1.dt H D F).2 t vt ⟨x, h2, h⟩ (gg_congr H F e hG) (vd_tr H F e hV)⟩
/-- `W^P` is a distinguished set. -/
theorem dt_set (P : M) : ∃ X, (∀ t, E t X ↔ IB E T R (fun x => E x P) t) ∧ Dt E T R X := by
  haveI := H.nonempty
  obtain ⟨X, hX⟩ := sep_dq H (R := fun (_ : Unit) t => IB E T R (fun x => E x P) t) (D.dIB (Ctx.c P) (by vr)) () T
  have hX' : ∀ t, E t X ↔ IB E T R (fun x => E x P) t := fun t => (hX t).trans ⟨fun h => h.2, fun h => ⟨F.VT (ib_v H D F h), h⟩⟩
  refine ⟨X, hX', fun t ht => ?_, fun t vt ⟨x, hx, hlt⟩ hG hV => ?_⟩
  · have hW := (hX' t).1 ht
    obtain ⟨h1, h2⟩ := ib_G H D F hW
    refine ⟨ib_v H D F hW, ?_, gg_congr H F (fun d _ _ => (hX' d).symm) h1, vd_tr H F (fun d _ _ => (hX' d).symm) h2⟩
    obtain ⟨Y, hY, k, hk, h3, h4⟩ := hW
    obtain ⟨_, ⟨g, hg⟩, _⟩ := (h3.dt H D F).1 t h4
    refine wr_ti H hg.1 (P := fun t => ∃ g, Wr E R X g t) (Dq.ex (by refine Dq.any ?_; dx [D.dWr])) (fun y hy ih => ?_) hg
    exact wr_step H D ((hX' y).2 ⟨Y, hY, k, hk, h3, hy⟩) fun s hs hlt => ih s ((ib_Y H D F (B := fun x => E x P) hY hk h3 hy (Or.inr hlt)).1 ((hX' s).1 hs)) hlt
  · exact (hX' t).2 (ib_reg H D F ((hX' x).1 hx) (Or.inr hlt) vt (gg_congr H F (fun d _ _ => hX' d) hG) (vd_tr H F (fun d _ _ => hX' d) hV))
theorem exV : ExB E T R fun _ => True := by
  haveI := H.nonempty
  rintro P _ a _ η ηT ⟨h0, htr, hD, hG, hV, h8⟩
  obtain ⟨X, hX, hXD⟩ := dt_set H D F P
  obtain ⟨vη, hG'⟩ := (gg_iff H D F h0).1 hG
  have e : ∀ t d, R.V d → R.lt d t → (IB E T R (fun x => E x P) d ↔ E d X) := fun t d _ _ => (hX d).symm
  obtain ⟨Y, h1, h2⟩ := ext_set H D F hXD vη (gg_congr H F (e η) hG') (vd_tr H F (e η) (vd_of H D F hV)) fun γ vγ hB hGγ hVγ => (hX γ).2
    (h8 γ (F.VT vγ) hB ((gg_iff H D F h0).2 ⟨vγ, gg_congr H F (fun d vd hd => (e γ d vd hd).symm) hGγ⟩)
      (vdA_of H D F hD vγ (vd_tr H F (fun d vd hd => (e γ d vd hd).symm) hVγ)))
  obtain ⟨h, hh⟩ := h1.ds H D F
  exact ⟨Y, trivial, h, trivial, hh, h2⟩
omit F in
theorem daV : DaB E T R fun _ => True := by
  haveI := H.nonempty
  intro P _
  obtain ⟨a, ha⟩ := dat_ex H D (T := T) (U := fun x => IB E T R fun y => E y x) D.uIB P
  exact ⟨a, trivial, ha⟩
omit D F in
theorem emp_ex : ∃ z, ∀ y, ¬ E y z := by
  haveI := H.nonempty
  obtain ⟨z, hz⟩ := sep_dq H (R := fun (_ : Unit) y => ¬ y = y) (by dx []) () (Classical.arbitrary M)
  exact ⟨z, fun y hy => ((hz y).1 hy).2 rfl⟩
omit D F in
/-- Transitive nonempty sets contain the empty set. -/
theorem emp_in {Q x : M} (hx : E x Q) (htr : ∀ x, E x Q → ∀ y, E y x → E y Q) {z : M} (hz : ∀ y, ¬ E y z) : E z Q := by
  haveI := H.nonempty
  by_contra h
  refine ind_dq H (P := fun x => ¬ E x Q) (by dx []) (fun x ih hx => ?_) x hx
  by_cases h1 : ∃ y, E y x
  · obtain ⟨y, hy⟩ := h1; exact ih y hy (htr x hx y hy)
  · push_neg at h1
    exact h (H.ext z x (fun u => ⟨fun h => absurd h (hz u), fun h => absurd h (h1 u)⟩) ▸ hx)
omit F in
theorem ne_of {z a : M} (hz : ∀ y, ¬ E y z) (hB : B z) (ha : B a) (hD : Dat E T R (IB E T R fun x => E x z) a) : NE E T R B := by
  have e : (IB E T R fun x => E x z) = fun x => E x z := funext fun x => propext ⟨fun ⟨Y, h, _⟩ => absurd h (hz Y), fun h => absurd h (hz x)⟩
  rw [e] at hD
  exact ⟨z, hB, a, ha, fun t ht => absurd ht (hz t), fun t _ _ ⟨x, hx, _⟩ => absurd hx (hz x), hD⟩
omit F in
theorem neV : NE E T R fun _ => True := by
  obtain ⟨z, hz⟩ := emp_ex H
  obtain ⟨a, _, ha⟩ := daV H D (T := T) (R := R) z trivial
  exact ne_of H D hz trivial trivial ha
omit F in
theorem Good.ne {Q : M} (h : Good E T R Q) : NE E T R fun x => E x Q := by
  obtain ⟨z, hz⟩ := emp_ex H
  have hzQ := emp_in H h.1 h.2.1 hz
  obtain ⟨a, h1, h2⟩ := h.2.2.2 z hzQ
  exact ne_of H D hz hzQ h1 h2

/-- **Change of the base point.** Let `U < θ, δ` and `δ ∈ 𝒢(U)`. If `c`, at most the stage of `δ`, is built from `U` over `θ`, then also over `δ`. -/
theorem base2 {U : M → Prop} {θ δ c a : M} (vθ : R.V θ) (vδ : R.V δ) (h1 : ∀ d, U d → R.lt d θ) (h2 : ∀ d, U d → R.lt d δ) (hG : Gg E T R U δ) (ha : R.st δ a)
    (hc : leR R c a) (h : Cc E T R U θ c) : Cc E T R U δ c := by
  haveI := H.nonempty
  have key : ∀ d, E d T → R.Sb θ c d → leR R δ d := by
    refine F.ind (fun d => R.Sb θ c d → leR R δ d) (by refine Dq.any ?_; dx [D.eSb, D.ele]) fun d dT ih hd => ?_
    obtain ⟨vd, hθd, cT⟩ := F.sbV hd
    rcases F.tot dT (F.VT vδ) with hlt | rfl | hlt
    · exfalso
      rcases F.ixB vδ vd hlt with hB | ⟨π, hπ, hle⟩
      · have hU : U d := hG.2 d dT hB fun e eT he => by
          obtain ⟨_, ve, h3, h4⟩ := F.KV he
          rcases F.tot eT (F.VT vθ) with h5 | h5 | h5
          · exact h.2 e eT ((F.sbK hd he).1 h5)
          all_goals
            have h6 := ih e eT h4 ((F.sbK hd he).2 (by first | exact Or.inl h5.symm | exact Or.inr h5))
            exact absurd (F.tr h3 hlt) fun h => h6.elim (fun e => F.irr (e ▸ h)) fun h' => F.irr (F.tr h h')
        have h3 := h1 d hU
        exact hθd.elim (fun e => F.irr (e ▸ h3)) fun h' => F.irr (F.tr h3 h')
      · obtain ⟨_, h3, ⟨e, he⟩, h4⟩ := F.ixV hπ
        rcases hle with rfl | hle
        · have h5 := F.ixS hπ he ha
          have h6 := F.sbH h.1 hd he
          exact hc.elim (fun e => F.irr (F.tr h5 (e ▸ h6))) fun h' => F.irr (F.tr h5 (F.tr h6 h'))
        · rcases h4 with rfl | ⟨vπ, h4⟩
          · exact F.irr (F.tr hle (F.Vk vδ))
          · have := ih π (F.VT vπ) h4 (F.sbI hd hπ vπ)
            exact this.elim (fun e => F.irr (e ▸ hle)) fun h' => F.irr (F.tr hle h')
    · exact Or.inl rfl
    · exact Or.inr hlt
  obtain ⟨h3, h4⟩ := F.sbR vθ vδ (F.hsT h.1) (fun d hd => key d (F.VT (F.sbV hd).1) hd) fun e he => h2 e (h.2 e (F.VT (F.crV he).1) he)
  exact ⟨h4 h.1, fun d dT hd => h.2 d dT (h3 d hd)⟩
end
end ROCF.Ln
