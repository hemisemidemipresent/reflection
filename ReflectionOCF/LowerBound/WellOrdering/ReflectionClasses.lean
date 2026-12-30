import ReflectionOCF.LowerBound.WellOrdering.Tables

/-!
# `𝒢(W) ⊆ W` inside `KP + Π_N`-reflection

`refl0`: reflection in the universe. `top_set`: for `v ∈ 𝒢(W)` there is a set `Q` which reflects on the degree of the topmost index of `v`; this is an induction along the
coefficients at level `N-1`, each step one use of `Π_N`-reflection. `climb`: from there down the chain of indices to `v`; raising a degree at level `j` with `Λ^{m_{j+1}}·c` is
an induction on `c`, along the accessible part that belongs to `v`. `use`: `∈`-induction. `g_sub`: the result.
-/
namespace ROCF.Ln
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

section
variable {M : Type} {E : M → M → Prop} {T : M} {R : Rl M} {L n : ℕ}
/-- `RS` for the universe. -/
def RV (E : M → M → Prop) (T : M) (R : Rl M) (L : ℕ) (k : M) : Prop := ∀ j, j < L → R.Lv j k → RB E T R j (fun _ => True) k
theorem DR.dRV (D : DR E R) [Nonempty M] {Γ : Type} [Ctx M Γ] {f : Γ → M} (hf : Vr f) : Dq E false fun γ => RV E T R L (f γ) := by
  refine LV.dq (k := L + 3) (b := true) (R := fun B γ => ∀ j, j < L → R.Lv j (f γ) → RB E T R j B (f γ)) ?_
  refine LV.allLt L (R := fun j B γ => R.Lv j (f γ) → RB E T R j B (f γ)) fun j hj => ?_
  exact LV.imp (LV.base (R := fun γ => R.Lv j (f γ)) (D.eLv j hf)) (LV.upto (by omega) (D.lRB j hf))
theorem DR.dRS (D : DR E R) [Nonempty M] {Γ : Type} [Ctx M Γ] {f g : Γ → M} (hf : Vr f) (hg : Vr g) : Dq E false fun γ => RS E T R (f γ) (g γ) := by
  refine Dq.a2 (R := RS E T R) ?_ hf hg; unfold RS
  exact Dq.ex (Dq.ex (Dq.any (Dq.and (D.dTab (by vr) (by vr)) (Dq.and (by dx []) (dinw (by vr) (by vr) (by vr))))))
theorem DR.dVd (D : DR E R) [Nonempty M] {Γ : Type} [Ctx M Γ] {f g : Γ → M} (hf : Vr f) (hg : Vr g) : Dq E false fun γ => Vd E T R (IB E T R fun x => E x (f γ)) (g γ) := by
  refine Dq.a2 (R := fun P t => Vd E T R (IB E T R fun x => E x P) t) ?_ hf hg; unfold Vd
  refine Dq.or (Dq.any (D.eNx (by vr))) (Dq.ex (Dq.and (Dq.any (D.est (by vr) (by vr))) (Dq.ex (Dq.ex (Dq.and (Dq.all ?_) (Dq.any (D.dWr (by vr) (by vr) (by vr))))))))
  refine Dq.any (Dq.iff (by dx []) (Dq.and (by dx []) ?_))
  exact D.dCc (U := fun a => IB E T R fun x => E x a) D.uIB (by vr) (by vr) (by vr)

variable (H : ModelKPRef E 3) (D : DR E R) (F : Fc E T R L n)
include H D F
theorem bw_iff {B : M → Prop} {θ : M} : BW E T R B θ ↔ ∀ d, IB E T R B d → R.lt d θ :=
  ⟨fun h d ⟨Y, h1, k, h2, h3, h4⟩ => h Y h1 k h2 h3 d h4, fun h Y h1 k h2 h3 x hx => h x ⟨Y, h1, k, h2, h3, hx⟩⟩
theorem lg_cc {B : M → Prop} (h0 : NE E T R B) {θ ν c : M} (h : Lg1 E T R B θ ν) (hc : R.Cf ν c) : Cc E T R (IB E T R B) θ c :=
  let ⟨h1, h2⟩ := h.2.2 c (F.cfT hc) hc; ⟨h1, fun d _ hd => (cb_iff H D F h0).1 h2 d hd⟩
/-- Coefficients of degrees along the chain of `δ`. -/
theorem lg_of {B : M → Prop} (h0 : NE E T R B) {δ γ ν : M} (vδ : R.V δ) (hγ : δ = γ ∨ R.Bl δ γ) (hd : R.dg γ ν) (hK : KS E T R (IB E T R B) δ) (hW : ∀ d, IB E T R B d → R.lt d δ) :
    Lg E T R B ν := by
  refine ⟨δ, F.VT vδ, vδ, (bw_iff H D F).2 hW, fun c _ hc => ?_⟩
  obtain ⟨h1, h2⟩ := F.coC hγ hd hc
  exact ⟨h1, (cb_iff H D F h0).2 fun d hd => hK d (F.VT (F.crV hd).1) (h2 d hd)⟩
theorem taV : TaB E T R fun _ => True := fun P _ => let ⟨A, w, h1, h2⟩ := tab_ex H D F P; ⟨A, trivial, w, trivial, h1, h2⟩
theorem rvI {k : M} (h : ∀ ν, E ν T → R.Lw ν k → Lg E T R (fun _ => True) ν → (∀ i, E i T → R.Ky ν i → R.ll i k → RV E T R L i) → ∀ ρ, E ρ T → GG E T R (fun _ => True) ρ →
    ∃ P, Good E T R P ∧ (∀ i, E i T → R.Ky ν i → RS E T R P i) ∧ Lg E T R (fun x => E x P) ν ∧ GG E T R (fun x => E x P) ρ) : RV E T R L k := by
  intro j hj hk
  rw [rb_iff H D F]
  intro ν νT hν hL hlow ρ ρT hρ
  obtain ⟨P, h1, h2, h3⟩ := h ν νT hν hL (fun i iT hi hl j' hj' hi' => by
    obtain ⟨j'', h1, h2⟩ := F.lv2 hj hk hl
    obtain rfl := F.lv3 hj' (by omega) hi' h2
    exact hlow i iT hi hl j' h1 hi') ρ ρT hρ
  obtain ⟨A, w, h4, h5⟩ := tab_ex H D F P
  refine ⟨P, trivial, A, trivial, w, trivial, h4, h5, h1, fun i iT hi => ?_, h3⟩
  obtain ⟨A', w', h6, h7, h8⟩ := h2 i iT hi
  exact (tab_uniq H D F h6 h4 P h7 h5 i iT).1 h8
section
variable (hL : 1 ≤ L) (HN : ModelKPRef E (L + 2))
include hL HN
/-- **`Π_N`-reflection.** -/
theorem refl0 {ν ρ : M} (νT : E ν T) (hν : Lg E T R (fun _ => True) ν) (hR : ∀ i, E i T → R.Ky ν i → RV E T R L i) (hρ : GG E T R (fun _ => True) ρ) :
    ∃ Q, Good E T R Q ∧ (∀ i, E i T → R.Ky ν i → RS E T R Q i) ∧ Lg E T R (fun x => E x Q) ν ∧ GG E T R (fun x => E x Q) ρ := by
  haveI := H.nonempty
  obtain ⟨θ, θT, hθ⟩ := hν
  obtain ⟨Q, _, htr, hq, h1, h2, h3, h4, h5, h6⟩ := refl_lv HN (γ := ())
    (LV.and (LV.upto (by omega) D.lExB) (LV.and (LV.upto (by omega) D.lDaB) (LV.and (LV.upto (by omega) D.lTaB)
      (LV.and (LV.upto (by omega) (D.lLg1 (f := fun _ => θ) (g := fun _ => ν) (by vr) (by vr))) (LV.and (LV.upto (by omega) (D.lGG (f := fun _ => ρ) (by vr)))
        (LV.tall (k := L + 1) (R := fun B (_ : Unit) i => R.Ky ν i → ∀ j, j < L → R.Lv j i → RB E T R j B i)
          (LV.imp (LV.base (R := fun q : Unit × M => R.Ky ν q.2) (D.eKy (by vr) (by vr))) (LV.allLt L (R := fun j B (q : Unit × M) => R.Lv j q.2 → RB E T R j B q.2) fun j hj =>
            LV.imp (LV.base (R := fun q : Unit × M => R.Lv j q.2) (D.eLv j (by vr))) (LV.upto (by omega) (D.lRB j (by vr)))))))))))
    ⟨exV H D F, daV H D, taV H D F, hθ, hρ, hR⟩ ![T]
  have hT : E T Q := hq 0
  refine ⟨Q, ⟨hT, htr, h1, h2⟩, fun i iT hi => ?_, ⟨θ, θT, h4⟩, h5⟩
  obtain ⟨j, hj, hij⟩ := F.lvK hi
  exact (rb_rs H D F h3 j hj i iT hij).1 (h6 i iT hi j hj hij)
theorem top_set {v τ m : M} (vv : R.V v) (hG : GG E T R (fun _ => True) v) (hW : ∀ d, IB E T R (fun _ => True) d → R.lt d v)
    (hTI : ∀ a, R.st v a → ∀ P : M → Prop, Dq E false (fun q : Unit × M => P q.2) → (∀ c, E c T → leR R c a → Cc E T R (IB E T R fun _ => True) v c →
      (∀ c', E c' T → Cc E T R (IB E T R fun _ => True) v c' → R.lt c' c → P c') → P c) → ∀ c, E c T → leR R c a → Cc E T R (IB E T R fun _ => True) v c → P c)
    (hτ : v = τ ∨ R.Bl v τ) (ht : R.Nx τ ∨ R.ix τ R.kk) (hm : R.dg τ m) :
    ∃ Q, Good E T R Q ∧ (∀ i, E i T → R.Ky m i → RS E T R Q i) ∧ Lg E T R (fun x => E x Q) m ∧ GG E T R (fun x => E x Q) v := by
  haveI := H.nonempty
  have h0 := neV H D (T := T) (R := R)
  obtain ⟨_, hK, _⟩ := (gg_iff H D F h0).1 hG
  refine refl0 H D F hL HN (F.dgB hm).1 (lg_of H D F h0 vv hτ hm hK hW) (fun i iT hi => ?_) hG
  rcases ht with ht | ht
  · exact rvI H D F fun ν νT hν hLν _ ρ ρT hρ => refl0 H D F hL HN νT hLν (fun i' _ hi' => absurd hi' (F.ruN ht hm hi hν i')) hρ
  · obtain ⟨_, _, ⟨b, hb⟩, _⟩ := F.ixV ht
    obtain ⟨a, ha⟩ : ∃ a, R.st v a := by
      rcases hτ with rfl | hτ
      · exact ⟨b, hb⟩
      · obtain ⟨_, _, _, π, h1, _⟩ := F.BlI hτ; exact (F.ixV h1).2.2.1
    obtain ⟨h1, h2, h3⟩ := F.coS hτ hb ha
    have bT := (F.stB hb).2.1
    refine hTI a ha (fun c => ∀ k, R.Tp c k → RV E T R L k) (Dq.all (Dq.imp (Dq.any (D.eTp (by vr) (by vr))) (D.dRV (by vr)))) (fun c cT hca hc ih k hk => ?_) b bT h1
      ⟨h2, fun d dT hd => hK d dT (h3 d hd)⟩ i (F.ruK ht hm hb i hi)
    refine rvI H D F fun ν νT hν hLν hlow ρ ρT hρ => refl0 H D F hL HN νT hLν (fun i iT hi => ?_) hρ
    rcases F.tp hk hν i hi with h4 | ⟨c', h4, h5, h6⟩
    · exact hlow i iT hi h4
    · obtain ⟨θ, θT, hθ⟩ := hLν
      have hca' : leR R c' a := Or.inr (hca.elim (fun e => e ▸ h4) fun h => F.tr h4 h)
      exact ih c' (F.cfT h5) (base2 H D F hθ.1 vv ((bw_iff H D F).1 hθ.2.1) hW ((gg_iff H D F h0).1 hG).2 ha hca' (lg_cc H D F h0 hθ h5)) h4 i h6
end

/-! ## Sets -/
section
variable {δ Q : M} (vδ : R.V δ)
include vδ
/-- Raising a degree. -/
theorem raise (hQ : Good E T R Q) (hG : GG E T R (fun x => E x Q) δ) (hW : ∀ d, IB E T R (fun x => E x Q) d → R.lt d δ) (hV : Vd E T R (IB E T R fun x => E x Q) δ) {m a b : M}
    (hm : ∀ i, E i T → R.Ky m i → RS E T R Q i) (ha : R.st δ a) (hb : leR R b a) (bT : E b T) (hbC : Cc E T R (IB E T R fun x => E x Q) δ b) : ∀ k, R.Up m b k → RS E T R Q k := by
  haveI := H.nonempty
  have h0 := hQ.ne H D
  have hG' := ((gg_iff H D F h0).1 hG).2
  obtain h1 | ⟨a', ha', S, g, hS, hg⟩ := hV
  · exact absurd ha (F.stN h1)
  obtain rfl := F.st1 ha ha'
  have key : ∀ z, E z S → leR R z a → leR R z a → ∀ k, R.Up m z k → RS E T R Q k := by
    refine wr_ti H hg.1 (P := fun y => ∀ z, E z S → leR R z y → leR R z a → ∀ k, R.Up m z k → RS E T R Q k) ?_ (fun y hy ih z hz hzy hza => ?_) hg
    · exact Dq.all (Dq.imp (Dq.any (by dx [])) (Dq.imp (Dq.any (D.ele (by vr) (by vr))) (Dq.imp (Dq.any (D.ele (by vr) (by vr))) (Dq.all (Dq.imp (Dq.any (D.eUp (by vr) (by vr) (by vr))) (D.dRS (by vr) (by vr)))))))
    rcases hzy with rfl | hzy
    swap; · exact ih z hz hzy z hz (Or.inl rfl) hza
    intro k hk
    have zS := (hS z).1 hz
    refine (rs_iff H D F (F.upT hk).1).2 fun ν νT hν hLν hlow ρ ρT hρ => ?_
    rcases F.up hk hν with ⟨k0, h1, h2, h3⟩ | ⟨k1, h1, h2, h3⟩
    · exact (rs_iff H D F (F.kyT h1).2).1 (hm k0 (F.kyT h1).2 h1) ν νT h2 hLν (fun i iT hi hl => hlow i iT hi (h3 i hl)) ρ ρT hρ
    · refine (rs_iff H D F (F.kyT h1).2).1 (hm k1 (F.kyT h1).2 h1) ν νT h2 hLν (fun i iT hi hl => ?_) ρ ρT hρ
      rcases h3 i hi hl with h4 | ⟨c', h4, h5, h6⟩
      · exact hlow i iT hi h4
      · obtain ⟨θ, θT, hθ⟩ := hLν
        have hca' : leR R c' a := Or.inr (hza.elim (fun e => e ▸ h4) fun h => F.tr h4 h)
        have h7 := base2 H D F hθ.1 vδ ((bw_iff H D F).1 hθ.2.1) hW hG' ha hca' (lg_cc H D F h0 hθ h5)
        exact ih c' ((hS c').2 ⟨F.cfT h5, h7⟩) h4 c' ((hS c').2 ⟨F.cfT h5, h7⟩) (Or.inl rfl) hca' i h6
  exact key b ((hS b).2 ⟨bT, hbC⟩) hb hb
/-- **Down the chain of indices.** -/
theorem climb {η : M} (hQ : Good E T R Q) (hG : GG E T R (fun x => E x Q) δ) (hW : ∀ d, IB E T R (fun x => E x Q) d → R.lt d δ) (hV : Vd E T R (IB E T R fun x => E x Q) δ)
    (hη : δ = η ∨ R.Bl δ η) (vη : R.V η) (hR : ∀ m, R.dg η m → ∀ i, E i T → R.Ky m i → RS E T R Q i) :
    ∃ P, (δ = η ∧ P = Q ∨ E P Q) ∧ Good E T R P ∧ GG E T R (fun x => E x P) δ ∧ ∀ m, R.dg δ m → ∀ i, E i T → R.Ky m i → RS E T R P i := by
  haveI := H.nonempty
  have key : ∀ γ, E γ T → R.V γ → (δ = γ ∨ R.Bl δ γ) → (γ = η ∨ R.Bl γ η) →
      ∃ P, (γ = η ∧ P = Q ∨ E P Q) ∧ Good E T R P ∧ GG E T R (fun x => E x P) δ ∧ ∀ m, R.dg γ m → ∀ i, E i T → R.Ky m i → RS E T R P i := by
    refine F.ind (fun γ => R.V γ → (δ = γ ∨ R.Bl δ γ) → (γ = η ∨ R.Bl γ η) →
      ∃ P, (γ = η ∧ P = Q ∨ E P Q) ∧ Good E T R P ∧ GG E T R (fun x => E x P) δ ∧ ∀ m, R.dg γ m → ∀ i, E i T → R.Ky m i → RS E T R P i) ?_ fun γ γT ih vγ h1 h2 => ?_
    · refine Dq.imp (Dq.any (D.eV (by vr))) (Dq.imp (Dq.any (Dq.or (by dx []) (D.eBl (by vr) (by vr)))) (Dq.imp (Dq.any (Dq.or (by dx []) (D.eBl (by vr) (by vr)))) (Dq.ex ?_)))
      refine Dq.and (Dq.any (by dx [])) (Dq.and (Dq.any (D.dGood (by vr))) (Dq.and (Dq.any (D.dGG (by vr) (by vr))) (Dq.all (Dq.imp (Dq.any (D.edg (by vr) (by vr))) (Dq.all ?_)))))
      exact Dq.imp (Dq.any (by dx [])) (Dq.imp (Dq.any (D.eKy (by vr) (by vr))) (D.dRS (by vr) (by vr)))
    rcases h2 with rfl | h2
    · exact ⟨Q, Or.inl ⟨rfl, rfl⟩, hQ, hG, hR⟩
    obtain ⟨_, _, _, π, hπ, h3⟩ := F.BlI h2
    have vπ : R.V π := h3.elim (fun e => e ▸ vη) fun h => (F.BlI h).1
    obtain ⟨_, _, ⟨b, hb⟩, h4⟩ := F.ixV hπ
    have h5 : R.Sm π γ := h4.elim (fun e => absurd (F.Vk (e ▸ vπ : R.V R.kk)) F.irr) fun h => h.2
    obtain ⟨P, h6, h7, h8, h9⟩ := ih π (F.VT vπ) h5 vπ (Or.inr (F.BlC h1 hπ vπ)) h3
    obtain ⟨m', _, hm'⟩ := F.dgE vπ
    obtain ⟨ν, νT, hν⟩ := F.dgE vγ
    have hsub : ∀ x, E x P → E x Q := by
      rcases h6 with ⟨_, rfl⟩ | h6
      exacts [fun _ h => h, hQ.2.1 P h6]
    have hW' : ∀ d, IB E T R (fun x => E x P) d → R.lt d δ := fun d hd => hW d (ib_mono hsub hd)
    have h0 := h7.ne H D
    have hK := ((gg_iff H D F h0).1 h8).2.1
    have hV' : Vd E T R (IB E T R fun x => E x P) δ := vd_sub H D F (U := fun a => IB E T R fun x => E x a) D.uIB (x := P) (fun d _ _ hd => ib_mono hsub hd) hK hV
    obtain ⟨a, ha⟩ : ∃ a, R.st δ a := by
      rcases h1 with rfl | h1
      · exact ⟨b, hb⟩
      · obtain ⟨_, _, _, π, h1, _⟩ := F.BlI h1; exact (F.ixV h1).2.2.1
    obtain ⟨g1, g2, g3⟩ := F.coS h1 hb ha
    obtain ⟨k, k1, k2, k3⟩ := F.ru hπ vπ hν hm' hb
    have low : ∀ i, E i T → R.Ky ν i → R.ll i k → RS E T R P i := fun i iT hi hl => by
      rcases k3 i hi hl with h | h
      · exact h9 m' hm' i iT h
      · exact raise H D F vδ h7 h8 hW' hV' (h9 m' hm') ha g1 (F.stB hb).2.1 ⟨g2, fun d dT hd => hK d dT (g3 d hd)⟩ i h
    obtain ⟨P', p1, p2, p3, _, p4⟩ := (rs_iff H D F (F.kyT k1).2).1 (h9 m' hm' k (F.kyT k1).2 k1) ν νT k2 (lg_of H D F h0 vδ h1 hν hK hW') low δ (F.VT vδ) h8
    refine ⟨P', Or.inr (hsub P' p1), p2, p4, fun m hm => ?_⟩
    obtain rfl := F.dg1 hν hm
    exact p3
  obtain ⟨P, h1, h2⟩ := key δ (F.VT vδ) vδ (Or.inl rfl) hη
  exact ⟨P, h1, h2⟩
end
/-- **Use of the reflecting sets**, by `∈`-induction. -/
theorem use : ∀ Q η, E η T → Good E T R Q → GG E T R (fun x => E x Q) η → (∀ m, R.dg η m → ∀ i, E i T → R.Ky m i → RS E T R Q i) →
    ∀ γ, E γ T → R.Bl γ η → GG E T R (fun x => E x Q) γ → Vd E T R (IB E T R fun x => E x Q) γ → IB E T R (fun x => E x Q) γ := by
  haveI := H.nonempty
  refine ind_dq H (P := fun Q => ∀ η, E η T → Good E T R Q → GG E T R (fun x => E x Q) η → (∀ m, R.dg η m → ∀ i, E i T → R.Ky m i → RS E T R Q i) →
    ∀ γ, E γ T → R.Bl γ η → GG E T R (fun x => E x Q) γ → Vd E T R (IB E T R fun x => E x Q) γ → IB E T R (fun x => E x Q) γ) ?_ fun Q ih η ηT hQ hG hR γ γT hB hGγ hVγ => ?_
  · refine Dq.all (Dq.imp (Dq.any (by dx [])) (Dq.imp (Dq.any (D.dGood (by vr))) (Dq.imp (Dq.any (D.dGG (by vr) (by vr))) (Dq.imp ?_ ?_))))
    · exact Dq.all (Dq.imp (Dq.any (D.edg (by vr) (by vr))) (Dq.all (Dq.imp (Dq.any (by dx [])) (Dq.imp (Dq.any (D.eKy (by vr) (by vr))) (D.dRS (by vr) (by vr))))))
    · exact Dq.all (Dq.imp (Dq.any (by dx [])) (Dq.imp (Dq.any (D.eBl (by vr) (by vr))) (Dq.imp (Dq.any (D.dGG (by vr) (by vr))) (Dq.imp (D.dVd (by vr) (by vr)) (Dq.any (D.dIB (by vr) (by vr)))))))
  by_contra hγ
  have h0 := hQ.ne H D
  obtain ⟨vγ, vη, hlt, _⟩ := F.BlI hB
  have hG' := ((gg_iff H D F h0).1 hGγ).2
  have hW : ∀ d, IB E T R (fun x => E x Q) d → R.lt d γ := fun d hd => by
    rcases F.tot (F.VT (ib_v H D F hd)) γT with h | h | h
    exacts [h, absurd (h ▸ hd) hγ, absurd (ib_reg H D F hd (Or.inr h) vγ hG' hVγ) hγ]
  obtain ⟨P, h1, h2, h3, h4⟩ := climb H D F vγ hQ hGγ hW hVγ (Or.inr hB) vη hR
  have hP : E P Q := h1.resolve_left fun h => F.irr (h.1 ▸ hlt)
  have hsub : ∀ x, E x P → E x Q := hQ.2.1 P hP
  obtain ⟨a, ha, hD⟩ := hQ.2.2.2 P hP
  have hK := ((gg_iff H D F (h2.ne H D)).1 h3).2.1
  refine hγ (hQ.2.2.1 P hP a ha γ γT ⟨h2.ne H D, h2.2.1, hD, h3, vdA_of H D F hD vγ ?_, fun γ' hγ' hB' hG'' hV' => ?_⟩)
  · exact vd_sub H D F (U := fun a => IB E T R fun x => E x a) D.uIB (x := P) (fun d _ _ hd => ib_mono hsub hd) hK hVγ
  · exact ih P hP γ γT h2 h3 h4 γ' hγ' hB' hG'' (vd_of H D F hV')

/-- **`𝒢(W) ⊆ W`** for `v` such that transfinite induction holds up to its stage, along the terms built from `W` over `v`. -/
theorem g_sub (hL : 1 ≤ L) (HN : ModelKPRef E (L + 2)) {v : M} (vv : R.V v) (h1 : ∀ d, R.K v d → IB E T R (fun _ => True) d)
    (h2 : ∀ s, R.Bt v s → (∀ d, R.K s d → IB E T R (fun _ => True) d) → IB E T R (fun _ => True) s)
    (hTI : ∀ a, R.st v a → ∀ P : M → Prop, Dq E false (fun q : Unit × M => P q.2) → (∀ c, E c T → leR R c a → Cc E T R (IB E T R fun _ => True) v c →
      (∀ c', E c' T → Cc E T R (IB E T R fun _ => True) v c' → R.lt c' c → P c') → P c) → ∀ c, E c T → leR R c a → Cc E T R (IB E T R fun _ => True) v c → P c) :
    IB E T R (fun _ => True) v := by
  haveI := H.nonempty
  have h0 := neV H D (T := T) (R := R)
  have hK : KS E T R (IB E T R fun _ => True) v := fun d _ hd => h1 d hd
  have hG' : Gg E T R (IB E T R fun _ => True) v := ⟨hK, fun s _ hB h => h2 s hB fun d hd => h d (F.VT (F.KV hd).2.1) hd⟩
  have hG := (gg_iff H D F h0).2 ⟨vv, hG'⟩
  -- stages are accessible over subsets of `W`
  have vdT : ∀ {U : M → M → Prop}, (Dq E true fun q : (Unit × M) × M => U q.1.2 q.2) → ∀ x, (∀ d, R.V d → R.lt d v → U x d → IB E T R (fun _ => True) d) →
      KS E T R (U x) v → Vd E T R (U x) v := by
    intro U hU x hUW hKU
    rcases F.stE vv with h | ⟨a, ha⟩
    · exact Or.inl h
    obtain ⟨S, hS⟩ := sep_dq H (R := fun (_ : Unit) y => Cc E T R (U x) v y) (D.dCc hU (Ctx.c x) (Ctx.c v) (by vr)) () T
    obtain ⟨g1, g2⟩ := F.coA ha
    have aT := (F.stB ha).2.1
    obtain ⟨g, hg⟩ := hTI a ha (fun c => E c S → ∃ g, Wr E R S g c) (Dq.imp (Dq.any (by dx [])) (Dq.ex (Dq.any (D.dWr (by vr) (by vr) (by vr))))) (fun c cT hca hc ih hcS =>
      wr_step H D hcS fun z hz hlt => ih z ((hS z).1 hz).1 (cc_congr H F hUW ((hS z).1 hz).2) hlt hz) a aT (Or.inl rfl) ⟨g1, fun d dT hd => hK d dT (g2 d hd)⟩
        ((hS a).2 ⟨aT, g1, fun d dT hd => hKU d dT (g2 d hd)⟩)
    exact Or.inr ⟨a, ha, S, g, hS, hg⟩
  by_contra hv
  have hW : ∀ d, IB E T R (fun _ => True) d → R.lt d v := fun x hx => by
    by_contra hlt
    have hle : leR R v x := by
      rcases F.tot (F.VT (ib_v H D F hx)) (F.VT vv) with h | h | h
      exacts [absurd h hlt, Or.inl h.symm, Or.inr h]
    obtain ⟨Y, _, k, _, h3, h4⟩ := hx
    have e : ∀ d, R.V d → R.lt d v → (IB E T R (fun _ => True) d ↔ E d Y) := fun d _ hd =>
      ib_Y H D F trivial trivial h3 h4 (Or.inr (hle.elim (fun e => e ▸ hd) fun h => F.tr hd h))
    have hGY := gg_congr H F e hG'
    refine hv ?_
    rcases hle with rfl | hle
    · exact ⟨Y, trivial, k, trivial, h3, h4⟩
    · exact ⟨Y, trivial, k, trivial, h3, (h3.dt H D F).2 v vv ⟨x, h4, hle⟩ hGY
        (vdT (U := fun x d => E d x) (by dx []) Y (fun d vd hd h => (e d vd hd).2 h) hGY.1)⟩
  obtain ⟨τ, hτ, ht⟩ := F.top vv
  have vτ : R.V τ := hτ.elim (fun e => e ▸ vv) fun h => (F.BlI h).2.1
  obtain ⟨m, _, hm⟩ := F.dgE vτ
  obtain ⟨Q, q1, q2, _, q3⟩ := top_set H D F hL HN vv hG hW hTI hτ ht hm
  have hWQ : ∀ d, IB E T R (fun x => E x Q) d → R.lt d v := fun d hd => hW d (ib_mono (fun _ _ => trivial) hd)
  have hVQ : ∀ P, KS E T R (IB E T R fun x => E x P) v → Vd E T R (IB E T R fun x => E x P) v := fun P hKP =>
    vdT (U := fun a => IB E T R fun x => E x a) D.uIB P (fun d _ _ hd => ib_mono (fun _ _ => trivial) hd) hKP
  obtain ⟨P, _, p1, p2, p3⟩ := climb H D F vv q1 q3 hWQ (hVQ Q ((gg_iff H D F (q1.ne H D)).1 q3).2.1) hτ vτ fun m' hm' => by
    obtain rfl := F.dg1 hm hm'; exact q2
  obtain ⟨a, _, hD⟩ := daV H D (T := T) (R := R) P trivial
  have hKP := ((gg_iff H D F (p1.ne H D)).1 p2).2.1
  exact hv (exV H D F P trivial a trivial v (F.VT vv) ⟨p1.ne H D, p1.2.1, hD, p2, vdA_of H D F hD vv (hVQ P hKP), fun γ γT hB hGγ hVγ =>
    use H D F P v (F.VT vv) p1 p2 p3 γ γT hB hGγ (vd_of H D F hVγ)⟩)
end
end ROCF.Ln
