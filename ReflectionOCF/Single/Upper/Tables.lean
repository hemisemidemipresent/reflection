import ReflectionOCF.Single.Upper.Universe

/-!
# Iterated reflection inside `KP + Π_N`-reflection

`RS P k`, for a set `P` and a component `k` of a degree (a level `j` and a tree `ξ`): for every `ν` with `(ν_j, ν_{j+1}, …) < ξ` whose components `i` of lower level
satisfy `RS P i`, each `ρ ∈ 𝒢(W^P)` is in `𝒢(W^{P'})` for some `P' ∈ P` with `RS P' i` for all components `i` of `ν`. This is a recursion on `P` and the level; it is
carried out with tables (`Tab`), which exist (`tab_ex`) and are unique (`tab_uniq`). `RB j B`: the same for a class `B`, as a formula of complexity `Π_{j+3}`.
-/
namespace ROCF.Sw
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

section
variable {M : Type} (E : M → M → Prop) (T : M) (R : Rl M)
def inw (w P k : M) : Prop := ∃ p, E p w ∧ Pr E p P k
def Con (w ν ρ P : M) : Prop := Good E T R P ∧ (∀ i, E i T → R.Ky ν i → inw E w P i) ∧ Lg E T R (fun x => E x P) ν ∧ GG E T R (fun x => E x P) ρ
def PhS (w P k : M) : Prop := ∀ ν, E ν T → R.Lw ν k → Lg E T R (fun x => E x P) ν → (∀ i, E i T → R.Ky ν i → R.ll i k → inw E w P i) →
  ∀ ρ, E ρ T → GG E T R (fun x => E x P) ρ → ∃ P', E P' P ∧ Con E T R w ν ρ P'
def Tab (A w : M) : Prop := (∀ P, E P A → ∀ y, E y P → E y A) ∧ ∀ P, E P A → ∀ k, E k T → (inw E w P k ↔ PhS E T R w P k)
def RS (P k : M) : Prop := ∃ A w, Tab E T R A w ∧ E P A ∧ inw E w P k
/-- The same for classes, by levels. -/
def RB (j : ℕ) (B : M → Prop) (k : M) : Prop := ∀ ν, E ν T → R.Lw ν k → Lg E T R B ν → (∀ i, E i T → R.Ky ν i → R.ll i k → ∀ j', (_ : j' < j) → R.Lv j' i → RB j' B i) →
  ∀ ρ, E ρ T → GG E T R B ρ → ∃ P, B P ∧ ∃ A, B A ∧ ∃ w, B w ∧ Tab E T R A w ∧ E P A ∧ Con E T R w ν ρ P
termination_by j
def TaB (B : M → Prop) : Prop := ∀ P, B P → ∃ A, B A ∧ ∃ w, B w ∧ Tab E T R A w ∧ E P A
end

section
variable {M : Type} {E : M → M → Prop} {T : M} {R : Rl M} (D : DR E R) [Nonempty M]
section
variable {Γ : Type} [Ctx M Γ] {f g l k : Γ → M}
omit D in
theorem dinw (hf : Vr f) (hg : Vr g) (hl : Vr l) : Dq E true fun γ => inw E (f γ) (g γ) (l γ) := by
  refine Dq.a3 (R := inw E) ?_ hf hg hl; unfold inw; dz [d_pr]
include D
theorem DR.dCon (hf : Vr f) (hg : Vr g) (hl : Vr l) (hk : Vr k) : Dq E true fun γ => Con E T R (f γ) (g γ) (l γ) (k γ) := by
  refine Dq.sb (Δ := (((Unit × M) × M) × M) × M) (R := fun q => Con E T R q.1.1.1.2 q.1.1.2 q.1.2 q.2) ?_ (σ := fun γ => ((((() , f γ), g γ), l γ), k γ)) ((((ROCF.Sb.u.p hf).p hg).p hl).p hk)
  unfold Con
  refine Dq.and (D.dGood (by vz)) (Dq.and ?_ (Dq.and (D.dLg (by vz) (by vz)) (D.dGG (by vz) (by vz))))
  exact Dq.ball (by vz) (Dq.imp (D.eKy (by vz) (by vz)) (dinw (by vz) (by vz) (by vz)))
theorem DR.dPhS (hf : Vr f) (hg : Vr g) (hl : Vr l) : Dq E true fun γ => PhS E T R (f γ) (g γ) (l γ) := by
  refine Dq.a3 (R := PhS E T R) ?_ hf hg hl; unfold PhS
  refine Dq.ball (by vz) ?_
  refine Dq.imp (D.eLw (by vz) (by vz)) (Dq.imp (D.dLg (by vz) (by vz)) (Dq.imp ?_ ?_))
  · exact Dq.ball (by vz) (Dq.imp (D.eKy (by vz) (by vz)) (Dq.imp (D.ell (by vz) (by vz)) (dinw (by vz) (by vz) (by vz))))
  · refine Dq.ball (by vz) ?_
    refine Dq.imp (D.dGG (by vz) (by vz)) ?_
    refine Dq.bex (by vz) ?_
    exact D.dCon (by vz) (by vz) (by vz) (by vz)
theorem DR.dTab (hf : Vr f) (hg : Vr g) : Dq E true fun γ => Tab E T R (f γ) (g γ) := by
  refine Dq.a2 (R := Tab E T R) ?_ hf hg; unfold Tab
  refine Dq.and (by dz []) ?_
  refine Dq.ball (by vz) ?_
  refine Dq.ball (by vz) ?_
  exact Dq.iff (dinw (by vz) (by vz) (by vz)) (D.dPhS (by vz) (by vz) (by vz))
end
end

section
variable {M : Type} {E : M → M → Prop} {T : M} {R : Rl M} {n : ℕ} (H : ModelKPRef E 3) (D : DR E R) (F : Fc E T R n)
theorem phS_congr {w w' P k : M} (h1 : ∀ i, E i T → R.ll i k → (inw E w P i ↔ inw E w' P i)) (h2 : ∀ P', E P' P → ∀ i, E i T → (inw E w P' i ↔ inw E w' P' i)) :
    PhS E T R w P k ↔ PhS E T R w' P k := by
  unfold PhS Con
  refine forall_congr' fun ν => forall_congr' fun νT => forall_congr' fun hν => forall_congr' fun hL => ?_
  refine imp_congr (forall_congr' fun i => forall_congr' fun iT => forall_congr' fun hi => forall_congr' fun hl => h1 i iT hl) ?_
  refine forall_congr' fun ρ => forall_congr' fun _ => forall_congr' fun _ => exists_congr fun P' => and_congr_right fun hP' => and_congr_right fun _ => and_congr_left fun _ => ?_
  exact forall_congr' fun i => forall_congr' fun iT => forall_congr' fun _ => h2 P' hP' i iT
include F in
/-- Induction on levels. -/
theorem lev_ind {P : M → Prop} (h : ∀ k, E k T → (∀ i, E i T → R.ll i k → P i) → P k) : ∀ k, E k T → P k := by
  have key : ∀ m, ∀ j, j < m → j < (n + 1) → ∀ k, E k T → R.Lv j k → P k := by
    intro m
    induction m with
    | zero => intro j hj; omega
    | succ m ih =>
      intro j hj hL k kT hk
      refine h k kT fun i iT hi => ?_
      obtain ⟨j', h1, h2⟩ := F.lv2 hL hk hi
      exact ih j' (by omega) (by omega) i iT h2
  intro k kT
  refine h k kT fun i iT hi => ?_
  obtain ⟨j, hj, hk⟩ := F.lv1 hi
  obtain ⟨j', h1, h2⟩ := F.lv2 hj hk hi
  exact key (n + 1) j' (by omega) (by omega) i iT h2
include H D F
theorem tab_uniq {A w A' w' : M} (h : Tab E T R A w) (h' : Tab E T R A' w') : ∀ P, E P A → E P A' → ∀ k, E k T → (inw E w P k ↔ inw E w' P k) := by
  haveI := H.nonempty
  refine ind_dq H (P := fun P => E P A → E P A' → ∀ k, E k T → (inw E w P k ↔ inw E w' P k)) ?_ fun P ih hP hP' => ?_
  · exact Dq.any (Dq.imp (by dz []) (Dq.imp (by dz []) (Dq.ball (by vz) (Dq.iff (dinw (by vz) (by vz) (by vz)) (dinw (by vz) (by vz) (by vz))))))
  · refine lev_ind F fun k kT hk => ?_
    rw [h.2 P hP k kT, h'.2 P hP' k kT]
    exact phS_congr hk fun P' h1 => ih P' h1 (h.1 P hP P' h1) (h'.1 P hP' P' h1)
omit D F in
theorem un2 (a b : M) : ∃ c, ∀ u, E u c ↔ E u a ∨ E u b := by
  haveI := H.nonempty
  obtain ⟨p, hp⟩ := up_ex H a b
  obtain ⟨c, hc⟩ := un_ex H p
  refine ⟨c, fun u => (hc u).trans ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx, hu⟩; rcases (hp x).1 hx with rfl | rfl; exacts [Or.inl hu, Or.inr hu]
  · rintro (h | h); exacts [⟨a, (hp a).2 (Or.inl rfl), h⟩, ⟨b, (hp b).2 (Or.inr rfl), h⟩]
theorem tab_ex : ∀ P, ∃ A w, Tab E T R A w ∧ E P A := by
  haveI := H.nonempty
  refine ind_dq H (P := fun P => ∃ A w, Tab E T R A w ∧ E P A) (Dq.ex (Dq.ex (Dq.any (Dq.and (D.dTab (by vz) (by vz)) (by dz []))))) fun P ih => ?_
  have dR : Dq E true fun q : (Unit × M) × M => ∃ A, E A q.2 ∧ ∃ w, E w q.2 ∧ Tab E T R A w ∧ E q.1.2 A := by
    refine Dq.bex (by vz) ?_
    refine Dq.bex (by vz) ?_
    exact Dq.and (D.dTab (by vz) (by vz)) (by dz [])
  obtain ⟨v, hv⟩ := coll_dq H (R := fun P' y => ∃ A, E A y ∧ ∃ w, E w y ∧ Tab E T R A w ∧ E P' A) dR P fun P' hP' => by
    obtain ⟨A, w, h1, h2⟩ := ih P' hP'
    obtain ⟨y, hy⟩ := up_ex H A w
    exact ⟨y, A, (hy A).2 (Or.inl rfl), w, (hy w).2 (Or.inr rfl), h1, h2⟩
  obtain ⟨u1, hu1⟩ := un_ex H v
  obtain ⟨u2, hu2⟩ := un_ex H u1
  obtain ⟨A0, hA0⟩ := sep_dq H (R := fun (_ : Unit) Q => ∃ y, E y v ∧ ∃ A, E A y ∧ ∃ w, E w y ∧ Tab E T R A w ∧ E Q A) (by
    refine Dq.bex (by vz) ?_
    refine Dq.bex (by vz) ?_
    refine Dq.bex (by vz) ?_
    exact Dq.and (D.dTab (by vz) (by vz)) (by dz [])) () u2
  obtain ⟨w0, hw0⟩ := sep_dq H (R := fun (_ : Unit) p => ∃ y, E y v ∧ ∃ A, E A y ∧ ∃ w, E w y ∧ Tab E T R A w ∧ E p w ∧ ∃ Q, E Q A ∧ ∃ k, E k T ∧ Pr E p Q k) (by
    refine Dq.bex (by vz) ?_
    refine Dq.bex (by vz) ?_
    refine Dq.bex (by vz) ?_
    exact Dq.and (D.dTab (by vz) (by vz)) (by dz [d_pr])) () u2
  have mA : ∀ {Q}, E Q A0 ↔ ∃ y, E y v ∧ ∃ A, E A y ∧ ∃ w, E w y ∧ Tab E T R A w ∧ E Q A := fun {Q} => (hA0 Q).trans
    ⟨fun h => h.2, fun h => ⟨by obtain ⟨y, h1, A, h2, w, _, _, h3⟩ := h; exact (hu2 Q).2 ⟨A, (hu1 A).2 ⟨y, h1, h2⟩, h3⟩, h⟩⟩
  have mw : ∀ {Q k}, E k T → ∀ {A w}, Tab E T R A w → E Q A → E Q A0 → (inw E w0 Q k ↔ inw E w Q k) := by
    intro Q k kT A w hT hQ hQ0
    constructor
    · rintro ⟨p, hp, hpr⟩
      obtain ⟨_, y, _, A', _, w', _, hT', hp', Q', hQ', k', _, hpr'⟩ := (hw0 p).1 hp
      obtain ⟨rfl, rfl⟩ := hpr.inj hpr'
      exact (tab_uniq H D F hT' hT _ hQ' hQ _ kT).1 ⟨p, hp', hpr⟩
    · intro h
      obtain ⟨y, h1, A', h2, w', h3, hT', hQ'⟩ := mA.1 hQ0
      obtain ⟨p, hp, hpr⟩ := (tab_uniq H D F hT' hT _ hQ' hQ _ kT).2 h
      exact ⟨p, (hw0 p).2 ⟨(hu2 p).2 ⟨w', (hu1 w').2 ⟨y, h1, h3⟩, hp⟩, y, h1, A', h2, w', h3, hT', hp, Q, hQ', k, kT, hpr⟩, hpr⟩
  have tr0 : ∀ Q, E Q A0 → ∀ y, E y Q → E y A0 := fun Q hQ y hy => by
    obtain ⟨z, h1, A, h2, w, h3, hT, h4⟩ := mA.1 hQ; exact mA.2 ⟨z, h1, A, h2, w, h3, hT, hT.1 Q h4 y hy⟩
  have T0 : ∀ Q, E Q A0 → ∀ k, E k T → (inw E w0 Q k ↔ PhS E T R w0 Q k) := by
    intro Q hQ k kT
    obtain ⟨z, h1, A, h2, w, h3, hT, h4⟩ := mA.1 hQ
    rw [mw kT hT h4 hQ, hT.2 Q h4 k kT]
    exact phS_congr (fun i iT _ => (mw iT hT h4 hQ).symm) fun P' hP' i iT => (mw iT hT (hT.1 Q h4 P' hP') (tr0 Q hQ P' hP')).symm
  have hPA : ∀ P', E P' P → E P' A0 := fun P' hP' => by
    obtain ⟨y, h1, A, h2, w, h3, h4⟩ := hv P' hP'; exact mA.2 ⟨y, h1, A, h2, w, h3, h4⟩
  by_cases hP0 : E P A0
  · exact ⟨A0, w0, ⟨tr0, T0⟩, hP0⟩
  have nP : ∀ k, ¬ inw E w0 P k := by
    rintro k ⟨p, hp, hpr⟩
    obtain ⟨_, y, h1, A', h2, w', h3, hT', hp', Q', hQ', k', _, hpr'⟩ := (hw0 p).1 hp
    obtain ⟨rfl, rfl⟩ := hpr.inj hpr'
    exact hP0 (mA.2 ⟨y, h1, A', h2, w', h3, hT', hQ'⟩)
  -- one more step at `P`
  have stp : ∀ w', ∃ w'', (∀ Q, Q ≠ P → ∀ k, (inw E w'' Q k ↔ inw E w0 Q k)) ∧ ∀ k, E k T → (inw E w'' P k ↔ PhS E T R w' P k) := by
    intro w'
    obtain ⟨v2, hv2⟩ := coll_dq H (R := fun k p => Pr E p P k) (by dz [d_pr]) T fun k _ => pr_ex (up_ex H) P k
    obtain ⟨c, hc⟩ := sep_dq H (R := fun (_ : Unit) p => ∃ k, E k T ∧ Pr E p P k ∧ PhS E T R w' P k) (by
      refine Dq.bex (by vz) ?_
      exact Dq.and (d_pr (by vz) (by vz) (by vz)) (D.dPhS (by vz) (by vz) (by vz))) () v2
    obtain ⟨w'', hw''⟩ := un2 H w0 c
    refine ⟨w'', fun Q hQ k => ⟨?_, fun ⟨p, hp, hpr⟩ => ⟨p, (hw'' p).2 (Or.inl hp), hpr⟩⟩, fun k kT => ⟨?_, fun h => ?_⟩⟩
    · rintro ⟨p, hp, hpr⟩
      rcases (hw'' p).1 hp with hp | hp
      · exact ⟨p, hp, hpr⟩
      · obtain ⟨_, k', _, hpr', _⟩ := (hc p).1 hp
        exact absurd (hpr.inj hpr').1 hQ
    · rintro ⟨p, hp, hpr⟩
      rcases (hw'' p).1 hp with hp | hp
      · exact absurd ⟨p, hp, hpr⟩ (nP k)
      · obtain ⟨_, k', _, hpr', h⟩ := (hc p).1 hp
        obtain ⟨_, rfl⟩ := hpr.inj hpr'
        exact h
    · obtain ⟨p, hp, hpr⟩ := hv2 k kT
      exact ⟨p, (hw'' p).2 (Or.inr ((hc p).2 ⟨hp, k, kT, hpr, h⟩)), hpr⟩
  have nPQ : ∀ {Q}, E Q A0 → Q ≠ P := fun hQ e => hP0 (e ▸ hQ)
  -- all levels
  have lev : ∀ m : ℕ, ∃ w', (∀ Q, Q ≠ P → ∀ k, (inw E w' Q k ↔ inw E w0 Q k)) ∧ ∀ k, E k T → (∃ j, j < m ∧ j < (n + 1) ∧ R.Lv j k) → (inw E w' P k ↔ PhS E T R w' P k) := by
    intro m
    induction m with
    | zero => exact ⟨w0, fun _ _ _ => Iff.rfl, fun k _ ⟨j, hj, _⟩ => by omega⟩
    | succ m ihm =>
      obtain ⟨w', h1, h2⟩ := ihm
      obtain ⟨w'', h3, h4⟩ := stp w'
      refine ⟨w'', h3, fun k kT ⟨j, hj, hL, hk⟩ => (h4 k kT).trans (phS_congr (fun i iT hi => ?_) fun P' hP' i iT => ?_)⟩
      · obtain ⟨j', h5, h6⟩ := F.lv2 hL hk hi
        exact (h2 i iT ⟨j', by omega, by omega, h6⟩).trans (h4 i iT).symm
      · have := nPQ (hPA P' hP')
        exact (h1 P' this i).trans (h3 P' this i).symm
  obtain ⟨w', h1, h2⟩ := lev (n + 1)
  obtain ⟨w1, h3, h4⟩ := stp w'
  obtain ⟨A1, hA1⟩ := adj_ex H A0 P
  refine ⟨A1, w1, ⟨fun Q hQ y hy => ?_, fun Q hQ k kT => ?_⟩, (hA1 P).2 (Or.inr rfl)⟩
  · rcases (hA1 Q).1 hQ with hQ | rfl
    exacts [(hA1 y).2 (Or.inl (tr0 Q hQ y hy)), (hA1 y).2 (Or.inl (hPA y hy))]
  · rcases (hA1 Q).1 hQ with hQ | rfl
    · rw [h3 Q (nPQ hQ) k, T0 Q hQ k kT]
      exact phS_congr (fun i iT _ => (h3 Q (nPQ hQ) i).symm) fun P' hP' i iT => (h3 P' (nPQ (tr0 Q hQ P' hP')) i).symm
    · refine (h4 k kT).trans (phS_congr (fun i iT hi => ?_) fun P' hP' i iT => ?_)
      · obtain ⟨j, hj, hk⟩ := F.lv1 hi
        obtain ⟨j', h5, h6⟩ := F.lv2 hj hk hi
        exact (h2 i iT ⟨j', by omega, by omega, h6⟩).trans (h4 i iT).symm
      · have := nPQ (hPA P' hP')
        exact (h1 P' this i).trans (h3 P' this i).symm
/-- `RS` satisfies its recursion. -/
theorem rs_iff {P k : M} (kT : E k T) : RS E T R P k ↔ ∀ ν, E ν T → R.Lw ν k → Lg E T R (fun x => E x P) ν → (∀ i, E i T → R.Ky ν i → R.ll i k → RS E T R P i) →
    ∀ ρ, E ρ T → GG E T R (fun x => E x P) ρ → ∃ P', E P' P ∧ Good E T R P' ∧ (∀ i, E i T → R.Ky ν i → RS E T R P' i) ∧ Lg E T R (fun x => E x P') ν ∧ GG E T R (fun x => E x P') ρ := by
  obtain ⟨A, w, hT, hP⟩ := tab_ex H D F P
  have e : ∀ {Q i}, E Q A → E i T → (RS E T R Q i ↔ inw E w Q i) := fun {Q i} hQ iT =>
    ⟨fun ⟨A', w', hT', hQ', h⟩ => (tab_uniq H D F hT' hT Q hQ' hQ i iT).1 h, fun h => ⟨A, w, hT, hQ, h⟩⟩
  rw [e hP kT, hT.2 P hP k kT]
  unfold PhS Con
  refine forall_congr' fun ν => forall_congr' fun νT => forall_congr' fun hν => forall_congr' fun hL => ?_
  refine imp_congr (forall_congr' fun i => forall_congr' fun iT => forall_congr' fun hi => forall_congr' fun hl => (e hP iT).symm) ?_
  refine forall_congr' fun ρ => forall_congr' fun _ => forall_congr' fun _ => exists_congr fun P' => and_congr_right fun hP' => and_congr_right fun _ => and_congr_left fun _ => ?_
  exact forall_congr' fun i => forall_congr' fun iT => forall_congr' fun _ => (e (hT.1 P hP P' hP') iT).symm
theorem rb_iff {j : ℕ} {B : M → Prop} {k : M} : RB E T R j B k ↔ ∀ ν, E ν T → R.Lw ν k → Lg E T R B ν → (∀ i, E i T → R.Ky ν i → R.ll i k → ∀ j', j' < j → R.Lv j' i → RB E T R j' B i) →
    ∀ ρ, E ρ T → GG E T R B ρ → ∃ P, B P ∧ ∃ A, B A ∧ ∃ w, B w ∧ Tab E T R A w ∧ E P A ∧ Con E T R w ν ρ P := by
  rw [RB]
/-- For sets with tables the two versions agree. -/
theorem rb_rs {Q : M} (hQ : TaB E T R fun x => E x Q) : ∀ j, j < (n + 1) → ∀ k, E k T → R.Lv j k → (RB E T R j (fun x => E x Q) k ↔ RS E T R Q k) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj k kT hk
  rw [rb_iff H D F, rs_iff H D F kT]
  have low : ∀ ν, (∀ i, E i T → R.Ky ν i → R.ll i k → ∀ j', j' < j → R.Lv j' i → RB E T R j' (fun x => E x Q) i) ↔ (∀ i, E i T → R.Ky ν i → R.ll i k → RS E T R Q i) := by
    intro ν
    refine forall_congr' fun i => forall_congr' fun iT => forall_congr' fun hi => forall_congr' fun hl => ⟨fun h => ?_, fun h j' hj' hi' => (ih j' hj' (by omega) i iT hi').2 h⟩
    obtain ⟨j', h1, h2⟩ := F.lv2 hj hk hl
    exact (ih j' h1 (by omega) i iT h2).1 (h j' h1 h2)
  refine forall_congr' fun ν => forall_congr' fun νT => forall_congr' fun hν => forall_congr' fun hL => imp_congr (low ν) ?_
  refine forall_congr' fun ρ => forall_congr' fun ρT => forall_congr' fun hρ => exists_congr fun P => and_congr_right fun hP => ?_
  constructor
  · rintro ⟨A, _, w, _, h1, h2, h3, h4, h5⟩
    exact ⟨h3, fun i iT hi => ⟨A, w, h1, h2, h4 i iT hi⟩, h5⟩
  · rintro ⟨h3, h4, h5⟩
    obtain ⟨A, hA, w, hw, h1, h2⟩ := hQ P hP
    refine ⟨A, hA, w, hw, h1, h2, h3, fun i iT hi => ?_, h5⟩
    obtain ⟨A', w', h6, h7, h8⟩ := h4 i iT hi
    exact (tab_uniq H D F h6 h1 P h7 h2 i iT).1 h8
end

/-! ## Complexity -/
section
variable {M : Type} {E : M → M → Prop} {T : M} {R : Rl M} (D : DR E R) [Nonempty M]
include D
omit D in
theorem LV.upto {b : Bool} {k k' : ℕ} (h : k ≤ k') {Γ : Type} [Ctx M Γ] {R : (M → Prop) → Γ → Prop} (hR : LV E b k R) : LV E b k' R := by
  induction h with
  | refl => exact hR
  | step _ ih => exact ih.succ
omit D in
theorem LV.allLt {k : ℕ} {Γ : Type} [Ctx M Γ] : ∀ (m : ℕ) {R : ℕ → (M → Prop) → Γ → Prop}, (∀ j, j < m → LV E true k (R j)) → LV E true k fun B γ => ∀ j, j < m → R j B γ
  | 0, R, _ => (LV.base (R := fun _ => True) ((Dq.eq (Ctx.c (Classical.arbitrary M)) (Ctx.c (Classical.arbitrary M))).cg fun _ => ⟨fun _ => trivial, fun _ => rfl⟩)).cg
      fun B γ => ⟨fun _ j hj => by omega, fun _ => trivial⟩
  | m + 1, R, h => ((LV.allLt m fun j hj => h j (by omega)).and (h m (by omega))).cg fun B γ =>
      ⟨fun ⟨h1, h2⟩ j hj => by rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl; exacts [h1 j h, h2], fun h => ⟨fun j hj => h j (by omega), h m (by omega)⟩⟩
theorem DR.lRB : ∀ (j : ℕ) {Γ : Type} [Ctx M Γ] {f : Γ → M}, Vr f → LV E true (j + 3) fun B (γ : Γ) => RB E T R j B (f γ) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro Γ _ f hf
  refine LV.cg (R := fun B γ => ∀ ν, E ν T → R.Lw ν (f γ) → Lg E T R B ν → (∀ i, E i T → R.Ky ν i → R.ll i (f γ) → ∀ j', j' < j → R.Lv j' i → RB E T R j' B i) →
    ∀ ρ, E ρ T → GG E T R B ρ → ∃ P, B P ∧ ∃ A, B A ∧ ∃ w, B w ∧ Tab E T R A w ∧ E P A ∧ Con E T R w ν ρ P) (fun B γ => by rw [RB]) ?_
  refine LV.tall (R := fun B γ ν => R.Lw ν (f γ) → Lg E T R B ν → (∀ i, E i T → R.Ky ν i → R.ll i (f γ) → ∀ j', j' < j → R.Lv j' i → RB E T R j' B i) →
    ∀ ρ, E ρ T → GG E T R B ρ → ∃ P, B P ∧ ∃ A, B A ∧ ∃ w, B w ∧ Tab E T R A w ∧ E P A ∧ Con E T R w ν ρ P) ?_
  refine LV.imp (LV.base (R := fun q : Γ × M => R.Lw q.2 (f q.1)) (D.eLw (by vz) hf.s)) ?_
  refine LV.imp (LV.upto (by omega) (LV.step (b := false) (D.lLg (by vz)))) ?_
  refine LV.imp (LV.step ?_) ?_
  · refine LV.tall (R := fun B (γ : Γ × M) i => R.Ky γ.2 i → R.ll i (f γ.1) → ∀ j', j' < j → R.Lv j' i → RB E T R j' B i) ?_
    refine LV.imp (LV.base (R := fun q : (Γ × M) × M => R.Ky q.1.2 q.2) (D.eKy (by vz) (by vz))) ?_
    refine LV.imp (LV.base (R := fun q : (Γ × M) × M => R.ll q.2 (f q.1.1)) (D.ell (by vz) hf.s.s)) ?_
    refine LV.allLt j (R := fun j' B (q : (Γ × M) × M) => R.Lv j' q.2 → RB E T R j' B q.2) fun j' hj' => ?_
    exact LV.imp (LV.base (R := fun q : (Γ × M) × M => R.Lv j' q.2) (D.eLv j' (by vz))) (LV.upto (by omega) (ih j' hj' (by vz)))
  · refine LV.tall (R := fun B (γ : Γ × M) ρ => GG E T R B ρ → ∃ P, B P ∧ ∃ A, B A ∧ ∃ w, B w ∧ Tab E T R A w ∧ E P A ∧ Con E T R w γ.2 ρ P) ?_
    refine LV.imp (LV.upto (by omega) (LV.step (b := false) (D.lGG (by vz)))) ?_
    refine LV.upto (k := 2) (by omega) (LV.step ?_)
    refine LV.ex (LV.ex (LV.ex (LV.base (R := fun q : (((((Γ × M) × M) × M) × M) × M) => Tab E T R q.1.2 q.2 ∧ E q.1.1.2 q.1.2 ∧ Con E T R q.2 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2) ?_)))
    exact Dq.and (D.dTab (by vz) (by vz)) (Dq.and (by dz []) (D.dCon (by vz) (by vz) (by vz) (by vz)))
theorem DR.lExB : LV E true 2 fun B (_ : Unit) => ExB E T R B := by
  unfold ExB
  refine LV.all (LV.all (LV.tall (LV.imp (LV.base (R := fun q : ((Unit × M) × M) × M => Hyp E T R q.1.1.2 q.1.2 q.2) (D.dHyp (by vz) (by vz) (by vz))) ?_)))
  exact LV.step (D.lIB (by vz))
theorem DR.lDaB : LV E true 2 fun B (_ : Unit) => DaB E T R B := by
  unfold DaB
  exact LV.all (LV.step (LV.ex (LV.base (R := fun q : (Unit × M) × M => Dat E T R (IB E T R fun x => E x q.1.2) q.2) (D.dDaP (by vz) (by vz)))))
theorem DR.lTaB : LV E true 2 fun B (_ : Unit) => TaB E T R B := by
  unfold TaB
  refine LV.all (LV.step (LV.ex (LV.ex (LV.base (R := fun q : ((Unit × M) × M) × M => Tab E T R q.1.2 q.2 ∧ E q.1.1.2 q.1.2) ?_))))
  exact Dq.and (D.dTab (by vz) (by vz)) (by dz [])
end
end ROCF.Sw
