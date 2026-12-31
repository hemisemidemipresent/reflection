import ReflectionOCF.Single.Upper.Reflection

/-!
# Raising the coefficient bound of a reflection property

`raise`: if `Q` reflects on the indices of `(j, ξ, b)` and `b ≤ b'`, where induction holds along the values `≤ b'` built from `W^Q`, then `Q` reflects on the indices of `(j, ξ, b')`.
By `∈`-induction on `Q`, and downward induction on the level `j`. For a target `ζ < ξ` with coefficients `≤ b'` there are three cases (`Fc.dfi`): the coefficients are `≤ b`; there is `σ` with
`ζ < σ < ξ` whose coefficients are `≤ b` and built from the same values; or the last exponent of `ζ` is smaller than that of `ξ`, and then level `j + 1` is used.
-/
namespace ROCF.Sw
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

section
variable {M : Type} {E : M → M → Prop} {T : M} {R : Rl M} {n : ℕ}
/-- `Q` reflects on the indices of `(j, ξ, b)`. -/
def Ch (E : M → M → Prop) (T : M) (R : Rl M) (j : ℕ) (Q ξ b : M) : Prop := ∀ i, E i T → R.Ci j i ξ b → RS E T R Q i
theorem DR.dCh (D : DR E R) [Nonempty M] (j : ℕ) {Γ : Type} [Ctx M Γ] {f g l : Γ → M} (hf : Vr f) (hg : Vr g) (hl : Vr l) : Dq E false fun γ => Ch E T R j (f γ) (g γ) (l γ) := by
  refine Dq.a3 (R := Ch E T R j) ?_ hf hg hl; unfold Ch; dz [D.eCi j, D.dRS]
/-- Coefficients of `ξ` are `≤ b` and built from `W^Q`. -/
def Cb (E : M → M → Prop) (T : M) (R : Rl M) (Q ξ b : M) : Prop := ∀ c, R.Co ξ c → AQ E T R (fun x => E x Q) b c
theorem DR.dCb (D : DR E R) [Nonempty M] {Γ : Type} [Ctx M Γ] {f g l : Γ → M} (hf : Vr f) (hg : Vr g) (hl : Vr l) : Dq E false fun γ => Cb E T R (f γ) (g γ) (l γ) := by
  refine Dq.a3 (R := Cb E T R) ?_ hf hg hl; unfold Cb AQ; dz [D.eCo, D.ele, D.dCX]
/-- The statement of `raise` at level `j`. -/
def Rs (E : M → M → Prop) (T : M) (R : Rl M) (n j : ℕ) (Q0 b b' Q : M) : Prop := Good E T R Q → (∀ c, CX E T R (fun x => E x Q) c → CX E T R (fun x => E x Q0) c) →
  ∀ ξ, R.Ob ξ → R.Bd (n + 1 - j) ξ → Cb E T R Q ξ b → Ch E T R j Q ξ b → Ch E T R j Q ξ b'
theorem DR.dRs (D : DR E R) [Nonempty M] (j : ℕ) (Q0 b b' : M) : Dq E false fun q : Unit × M => Rs E T R n j Q0 b b' q.2 := by
  unfold Rs; dz [D.dGood, D.dCX, D.eOb, D.eBd (n + 1 - j), D.dCb, D.dCh j]

variable (H : ModelKPRef E 3) (D : DR E R) (F : Fc E T R n)
include H D F
theorem raise_step {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ n) {Q0 b b' : M} (Tb : R.Tm b) (Tb' : R.Tm b') (hb : leR R b b') (hTI : TIs E R (AQ E T R (fun x => E x Q0) b'))
    (IH : j < n → ∀ Q, Rs E T R n (j + 1) Q0 b b' Q) : ∀ Q, Rs E T R n j Q0 b b' Q := by
  haveI := H.nonempty
  refine ind_dq H (P := fun Q => Rs E T R n j Q0 b b' Q) (D.dRs j Q0 b b') fun Q ih hQ hQ0 ξ hξ hB hco hch => ?_
  have h0 := hQ.ne H D
  by_cases hne : ξ = R.z0
  · intro i _ hi; exact absurd hne (F.ciE hj hi).1
  have sub : ∀ {P}, E P Q → ∀ c, CX E T R (fun x => E x P) c → CX E T R (fun x => E x Q) c := fun hP c => CX.mono (hQ.2.1 _ hP)
  have hTIQ : TIs E R (AQ E T R (fun x => E x Q) b') := hTI.sub (fun x hx => ⟨hx.1, hQ0 x hx.2⟩) (dAQ H D Q b')
  obtain ⟨k, hk⟩ := F.idE hj hξ Tb hB
  have kT := (F.idT hj hk).1
  have kL := (F.idT hj hk).2.2.2.2
  have hRk : RS E T R Q k := hch k kT (F.ciI hj hk hne)
  -- the index itself
  have main : ∀ i, E i T → R.Id j i ξ b' → RS E T R Q i := by
    intro i iT hi
    have iL := (F.idT hj hi).2.2.2.2
    have key : ∀ ζ, Ex R (AQ E T R (fun x => E x Q) b') n ζ → R.lt ζ ξ → ∀ ν, E ν T → R.Tg ν ζ → R.Lw ν i → Lg E T R (fun x => E x Q) ν →
        (∀ i', E i' T → R.Ky ν i' → R.ll i' i → RS E T R Q i') → ∀ ρ, E ρ T → GG E T R (fun x => E x Q) ρ →
        ∃ P', E P' Q ∧ Good E T R P' ∧ (∀ i', E i' T → R.Ky ν i' → RS E T R P' i') ∧ Lg E T R (fun x => E x P') ν ∧ GG E T R (fun x => E x P') ρ := by
      refine ti_ex H D F (dAQ H D Q b') hTIQ n le_rfl (fun ζ => R.lt ζ ξ → ∀ ν, E ν T → R.Tg ν ζ → R.Lw ν i → Lg E T R (fun x => E x Q) ν →
        (∀ i', E i' T → R.Ky ν i' → R.ll i' i → RS E T R Q i') → ∀ ρ, E ρ T → GG E T R (fun x => E x Q) ρ →
        ∃ P', E P' Q ∧ Good E T R P' ∧ (∀ i', E i' T → R.Ky ν i' → RS E T R P' i') ∧ Lg E T R (fun x => E x P') ν ∧ GG E T R (fun x => E x P') ρ)
        (by dz [D.elt, D.eTg, D.eLw, D.dLg, D.eKy, D.ell, D.dRS, D.dGG, D.dGood]) fun ζ hζ ihζ hlt ν νT hT hν hLν hlow ρ ρT hρ => ?_
      obtain ⟨ζ', t1, _, t3, t4⟩ := F.lwD hj hi hν
      obtain rfl := F.tg1 hT t1
      have Bζ : R.Bd (n + 1 - j) ζ := F.BdD (by omega) hB hlt
      -- requests at `k` with a target whose coefficients are `≤ b`
      have ask : ∀ σ, R.lt σ ξ → Cb E T R Q σ b → ∃ P, E P Q ∧ Good E T R P ∧ Ch E T R j P σ b' ∧ (∀ i', E i' T → R.Ky ν i' → R.ll i' i → RS E T R P i') ∧
          Lg E T R (fun x => E x P) ν ∧ GG E T R (fun x => E x P) ρ := by
        intro σ hσ hcσ
        obtain ⟨ν', ν'T, h2, h3, h4⟩ := F.rq hj hk hσ (fun c hc => (hcσ c hc).1) νT F.z0T
        obtain ⟨P, p1, p2, p3, p4, p5⟩ := (rs_iff H D F kT).1 hRk ν' ν'T h2 (fun c cT hc => by
            rcases (h4 c).1 hc with h | h | rfl
            exacts [hLν c cT h, (hcσ c h).2, cx_z0 H D F h0]) (fun i' i'T hi' hl => by
            rcases (h3 i').1 hi' with h | h
            · exact (ci_ll F hj h kL hl).elim
            · exact hlow i' i'T h.1 (ll_tr F hj hj le_rfl kL iL hl)) ρ ρT hρ
        refine ⟨P, p1, p2, ?_, fun i' i'T hi' hl => p3 i' i'T ((h3 i').2 (Or.inr ⟨hi', ll_tr F hj hj le_rfl iL kL hl⟩)), fun c cT hc => p4 c cT ((h4 c).2 (Or.inl hc)), p5⟩
        exact ih P p1 p2 (fun c hc => hQ0 c (sub p1 c hc)) σ (F.ltT hσ).2.2.1 (F.BdD (by omega) hB hσ)
          (fun c hc => ⟨(hcσ c hc).1, p4 c (F.ObT (F.tmO (F.coT hc).2)) ((h4 c).2 (Or.inr (Or.inl hc)))⟩) fun i' i'T hi' => p3 i' i'T ((h3 i').2 (Or.inl hi'))
      rcases F.dfi hlt with hA | ⟨η, η', e1, e2, hη⟩ | ⟨σ, s1, s2, s3⟩
      · -- coefficients `≤ b`
        obtain ⟨P, p1, p2, p3, p4, p5, p6⟩ := ask ζ hlt fun c hc => ⟨let ⟨c', g1, g2⟩ := hA c hc; g2.tr F (hco c' g1).1, (hζ.2.2 c hc).2⟩
        exact ⟨P, p1, p2, fun i' i'T hi' => (t4 i' hi').elim (p4 i' i'T hi') (p3 i' i'T), p5, p6⟩
      · -- the last exponent is smaller
        have hjn : j < n := by
          by_contra hjn
          have e : n + 1 - j = 0 + 1 := by omega
          rw [e] at hB
          rw [F.Bd0 (F.lxB (by omega) hB e2)] at hη
          exact F.z0l hη
        have eB : n + 1 - j = (n - j) + 1 := by omega
        have Bη' : R.Bd (n + 1 - (j + 1)) η' := by
          have := F.lxB (k := n - j) (by omega) (eB ▸ hB) e2
          rwa [show n + 1 - (j + 1) = n - j by omega]
        have hη0 : η' ≠ R.z0 := fun h => F.z0l (h ▸ hη)
        obtain ⟨g1, _, g3⟩ := F.lxT e2
        obtain ⟨k1, hk1⟩ := F.idE (j := j + 1) (by omega) g1 Tb' Bη'
        have k1T := (F.idT (j := j + 1) (by omega) hk1).1
        have k1L := (F.idT (j := j + 1) (by omega) hk1).2.2.2.2
        have hR1 : RS E T R Q k1 := IH hjn Q hQ hQ0 η' g1 Bη' (fun c hc => hco c (g3 c hc)) (fun i' i'T hi' => hch i' i'T (F.ciS hjn hne e2 hi')) k1 k1T (F.ciI (by omega) hk1 hη0)
        obtain ⟨f1, _, f3⟩ := F.lxT e1
        obtain ⟨ν', ν'T, h2, h3, h4⟩ := F.rq (j := j + 1) (by omega) hk1 hη (fun c hc => (t3 c (f3 c hc)).1) νT F.z0T
        -- the index of `ζ` with bound `b'`
        have hRζ : ∀ i', E i' T → R.Id j i' ζ b' → RS E T R Q i' := by
          intro i' i'T hi'
          have i'L := (F.idT hj hi').2.2.2.2
          refine (rs_iff H D F i'T).2 fun ν2 ν2T hν2 hLν2 hlow2 ρ2 ρ2T hρ2 => ?_
          obtain ⟨ζ2, u1, u2, u3, _⟩ := F.lwD hj hi' hν2
          have u4 := F.tr u2 hlt
          refine ihζ ζ2 ⟨(F.ltT u2).2.2.1, F.BdD le_rfl hζ.2.1 u2, fun c hc => ⟨(u3 c hc).1, hLν2 c (F.cfT (u3 c hc).2) (u3 c hc).2⟩⟩ u2 u4 ν2 ν2T u1
            (F.lwM hj hi' hν2 hi u1 u4) hLν2 (fun i2 i2T hi2 hl => hlow2 i2 i2T hi2 (ll_tr F hj hj le_rfl iL i'L hl)) ρ2 ρ2T hρ2
        have split : ∀ i', R.Ky ν i' → R.ll i' i ∨ R.Id j i' ζ b' ∨ R.Ci (j + 1) i' η b' := fun i' hi' => by
          rcases t4 i' hi' with h | h
          · exact Or.inl h
          · rcases (F.ciE hj h).2 with h | ⟨_, η2, h, h'⟩
            · exact Or.inr (Or.inl h)
            · obtain rfl := F.lx1 h e1; exact Or.inr (Or.inr h')
        obtain ⟨P, p1, p2, p3, p4, p5⟩ := (rs_iff H D F k1T).1 hR1 ν' ν'T h2 (fun c cT hc => by
            rcases (h4 c).1 hc with h | h | rfl
            exacts [hLν c cT h, (hζ.2.2 c (f3 c h)).2, cx_z0 H D F h0]) (fun i' i'T hi' hl => by
            rcases (h3 i').1 hi' with h | h
            · exact (ci_ll F (by omega) h k1L hl).elim
            · rcases split i' h.1 with h' | h' | h'
              · exact hlow i' i'T h.1 h'
              · exact hRζ i' i'T h'
              · exact (ci_ll F (by omega) h' k1L hl).elim) ρ ρT hρ
        refine ⟨P, p1, p2, fun i' i'T hi' => p3 i' i'T ((h3 i').2 ?_), fun c cT hc => p4 c cT ((h4 c).2 (Or.inl hc)), p5⟩
        rcases split i' hi' with h' | h' | h'
        · exact Or.inr ⟨hi', ll_tr F hj (by omega) (by omega) iL k1L h'⟩
        · exact Or.inr ⟨hi', (F.llL hj (by omega) (F.idT hj h').2.2.2.2 k1L).2 (by omega)⟩
        · exact Or.inl h'
      · -- an expression between them
        have hcσ : Cb E T R Q σ b := fun c hc => by
          obtain ⟨⟨c1, g1, g2⟩, c2, g3, g4, g5⟩ := s3 c hc
          refine ⟨g2.tr F (hco c1 g1).1, CX.tr g4 g5 ?_⟩
          rcases g3 with rfl | g3
          exacts [cx_z0 H D F h0, (hζ.2.2 c2 g3).2]
        obtain ⟨P, p1, p2, p3, p4, p5, p6⟩ := ask σ s2 hcσ
        obtain ⟨i2, hi2⟩ := F.idE hj (F.ltT s2).2.2.1 Tb' (F.BdD (by omega) hB s2)
        have i2T := (F.idT hj hi2).1
        have i2L := (F.idT hj hi2).2.2.2.2
        have hR2 := p3 i2 i2T (F.ciI hj hi2 fun h => F.z0l (h ▸ s1))
        obtain ⟨P', q1, q2⟩ := (rs_iff H D F i2T).1 hR2 ν νT (F.lwM hj hi hν hi2 t1 s1) p5 (fun i' i'T hi' hl => p4 i' i'T hi' (ll_tr F hj hj le_rfl i2L iL hl)) ρ ρT p6
        exact ⟨P', hQ.2.1 P p1 P' q1, q2⟩
    refine (rs_iff H D F iT).2 fun ν νT hν hLν hlow ρ ρT hρ => ?_
    obtain ⟨ζ, t1, t2, t3, _⟩ := F.lwD hj hi hν
    exact key ζ ⟨(F.ltT t2).2.2.1, bd_up F (F.BdD (by omega) hB t2) (by omega) le_rfl, fun c hc => ⟨(t3 c hc).1, hLν c (F.cfT (t3 c hc).2) (t3 c hc).2⟩⟩ t2 ν νT t1 hν hLν hlow ρ ρT hρ
  intro i iT hi
  rcases (F.ciE hj hi).2 with h | ⟨hjn, η, h2, h3⟩
  · exact main i iT h
  · obtain ⟨g1, _, g3⟩ := F.lxT h2
    have Bη : R.Bd (n + 1 - (j + 1)) η := by
      have := F.lxB (k := n - j) (by omega) (show R.Bd (n - j + 1) ξ by rwa [show n - j + 1 = n + 1 - j by omega]) h2
      rwa [show n + 1 - (j + 1) = n - j by omega]
    exact IH hjn Q hQ hQ0 η g1 Bη (fun c hc => hco c (g3 c hc)) (fun i' i'T hi' => hch i' i'T (F.ciS hjn hne h2 hi')) i iT h3
/-- **Raising the bound.** -/
theorem raise {Q0 b b' : M} (Tb : R.Tm b) (Tb' : R.Tm b') (hb : leR R b b') (hTI : TIs E R (AQ E T R (fun x => E x Q0) b')) :
    ∀ m j, j + m = n → 1 ≤ j → ∀ Q, Rs E T R n j Q0 b b' Q := by
  intro m
  induction m with
  | zero => intro j hj h1; exact raise_step H D F h1 (by omega) Tb Tb' hb hTI fun h => by omega
  | succ m ih => intro j hj h1; exact raise_step H D F h1 (by omega) Tb Tb' hb hTI fun _ => ih (j + 1) (by omega) (by omega)
end
end ROCF.Sw
