import ReflectionOCF.LowerBound.Terms.Legality3

/-!
# Legal terms are definable over `V_ω`
-/
noncomputable section
open Ordinal Cardinal Set NaturalOps
namespace ROCF.Nt
open Own
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Tt
variable {N : ℕ} {B : Big N} {β : Ordinal.{0}}

/-! ## Decompositions -/
/-- Collapses `≥ t` met on the way down to the collapses `< t`. -/
inductive SbR (t : Tt) : Tt → Tt → Prop
  | h {x} : x.isC → ¬ Lt' x t → SbR t x x
  | cl {p r q} : SbR t p q → SbR t (cons p r) q
  | cr {p r q} : SbR t r q → SbR t (cons p r) q
  | w {x q} : SbR t x q → SbR t (w x) q
  | n {m q} : ¬ Lt' (nx m) t → SbR t m q → SbR t (nx m) q
  | p1 {π d s q} : ¬ Lt' (ps π d s) t → SbR t π q → SbR t (ps π d s) q
  | p2 {π d s q} : ¬ Lt' (ps π d s) t → SbR t d q → SbR t (ps π d s) q
  | p3 {π d s q} : ¬ Lt' (ps π d s) t → SbR t s q → SbR t (ps π d s) q
/-- The collapses `< t` at the ends. -/
inductive CrR (t : Tt) : Tt → Tt → Prop
  | h {x} : x.isC → Lt' x t → CrR t x x
  | cl {p r q} : CrR t p q → CrR t (cons p r) q
  | cr {p r q} : CrR t r q → CrR t (cons p r) q
  | w {x q} : CrR t x q → CrR t (w x) q
  | n {m q} : ¬ Lt' (nx m) t → CrR t m q → CrR t (nx m) q
  | p1 {π d s q} : ¬ Lt' (ps π d s) t → CrR t π q → CrR t (ps π d s) q
  | p2 {π d s q} : ¬ Lt' (ps π d s) t → CrR t d q → CrR t (ps π d s) q
  | p3 {π d s q} : ¬ Lt' (ps π d s) t → CrR t s q → CrR t (ps π d s) q
theorem dc_sbR : Dc 3 fun v => SbR (v 0) (v 1) (v 2) := by
  refine ind3 (fun S t x q => (x.isC ∧ ¬ Lt' x t ∧ q = x) ∨ (∃ p r, x = cons p r ∧ (S t p q ∨ S t r q)) ∨ (∃ y, x = Tt.w y ∧ S t y q) ∨ (∃ m, x = nx m ∧ ¬ Lt' x t ∧ S t m q) ∨
    ∃ π d s, x = ps π d s ∧ ¬ Lt' x t ∧ (S t π q ∨ S t d q ∨ S t s q)) ?_ ?_ ?_ ?_
  · repeat' first | exact dc_isC.s1 _ | dt dc_lt | dr1
  · rintro S S' h t x q (h1 | ⟨p, r, h1, h2⟩ | ⟨y, h1, h2⟩ | ⟨m, h1, h2, h3⟩ | ⟨π, d, s, h1, h2, h3⟩)
    exacts [Or.inl h1, Or.inr (Or.inl ⟨p, r, h1, h2.imp (h _ _ _) (h _ _ _)⟩), Or.inr (Or.inr (Or.inl ⟨y, h1, h _ _ _ h2⟩)), Or.inr (Or.inr (Or.inr (Or.inl ⟨m, h1, h2, h _ _ _ h3⟩))),
      Or.inr (Or.inr (Or.inr (Or.inr ⟨π, d, s, h1, h2, h3.imp (h _ _ _) (Or.imp (h _ _ _) (h _ _ _))⟩)))]
  · rintro t x q (⟨h1, h2, rfl⟩ | ⟨p, r, rfl, h2 | h2⟩ | ⟨y, rfl, h2⟩ | ⟨m, rfl, h2, h3⟩ | ⟨π, d, s, rfl, h2, h3 | h3 | h3⟩)
    exacts [.h h1 h2, .cl h2, .cr h2, .w h2, .n h2 h3, .p1 h2 h3, .p2 h2 h3, .p3 h2 h3]
  · intro Ok hOk t x q h
    induction h with
    | h h1 h2 => exact hOk [] _ _ _ (by simp) (Or.inl ⟨h1, h2, rfl⟩)
    | @cl p r q _ ih => exact hOk [(t, p, q)] _ _ _ (by simpa using ih) (Or.inr (Or.inl ⟨p, r, rfl, Or.inl (by simp)⟩))
    | @cr p r q _ ih => exact hOk [(t, r, q)] _ _ _ (by simpa using ih) (Or.inr (Or.inl ⟨p, r, rfl, Or.inr (by simp)⟩))
    | @w x q _ ih => exact hOk [(t, x, q)] _ _ _ (by simpa using ih) (Or.inr (Or.inr (Or.inl ⟨x, rfl, by simp⟩)))
    | @n m q h1 _ ih => exact hOk [(t, m, q)] _ _ _ (by simpa using ih) (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, h1, by simp⟩))))
    | @p1 π d s q h1 _ ih => exact hOk [(t, π, q)] _ _ _ (by simpa using ih) (Or.inr (Or.inr (Or.inr (Or.inr ⟨π, d, s, rfl, h1, Or.inl (by simp)⟩))))
    | @p2 π d s q h1 _ ih => exact hOk [(t, d, q)] _ _ _ (by simpa using ih) (Or.inr (Or.inr (Or.inr (Or.inr ⟨π, d, s, rfl, h1, Or.inr (Or.inl (by simp))⟩))))
    | @p3 π d s q h1 _ ih => exact hOk [(t, s, q)] _ _ _ (by simpa using ih) (Or.inr (Or.inr (Or.inr (Or.inr ⟨π, d, s, rfl, h1, Or.inr (Or.inr (by simp))⟩))))
theorem dc_crR : Dc 3 fun v => CrR (v 0) (v 1) (v 2) := by
  refine ind3 (fun S t x q => (x.isC ∧ Lt' x t ∧ q = x) ∨ (∃ p r, x = cons p r ∧ (S t p q ∨ S t r q)) ∨ (∃ y, x = Tt.w y ∧ S t y q) ∨ (∃ m, x = nx m ∧ ¬ Lt' x t ∧ S t m q) ∨
    ∃ π d s, x = ps π d s ∧ ¬ Lt' x t ∧ (S t π q ∨ S t d q ∨ S t s q)) ?_ ?_ ?_ ?_
  · repeat' first | exact dc_isC.s1 _ | dt dc_lt | dr1
  · rintro S S' h t x q (h1 | ⟨p, r, h1, h2⟩ | ⟨y, h1, h2⟩ | ⟨m, h1, h2, h3⟩ | ⟨π, d, s, h1, h2, h3⟩)
    exacts [Or.inl h1, Or.inr (Or.inl ⟨p, r, h1, h2.imp (h _ _ _) (h _ _ _)⟩), Or.inr (Or.inr (Or.inl ⟨y, h1, h _ _ _ h2⟩)), Or.inr (Or.inr (Or.inr (Or.inl ⟨m, h1, h2, h _ _ _ h3⟩))),
      Or.inr (Or.inr (Or.inr (Or.inr ⟨π, d, s, h1, h2, h3.imp (h _ _ _) (Or.imp (h _ _ _) (h _ _ _))⟩)))]
  · rintro t x q (⟨h1, h2, rfl⟩ | ⟨p, r, rfl, h2 | h2⟩ | ⟨y, rfl, h2⟩ | ⟨m, rfl, h2, h3⟩ | ⟨π, d, s, rfl, h2, h3 | h3 | h3⟩)
    exacts [.h h1 h2, .cl h2, .cr h2, .w h2, .n h2 h3, .p1 h2 h3, .p2 h2 h3, .p3 h2 h3]
  · intro Ok hOk t x q h
    induction h with
    | h h1 h2 => exact hOk [] _ _ _ (by simp) (Or.inl ⟨h1, h2, rfl⟩)
    | @cl p r q _ ih => exact hOk [(t, p, q)] _ _ _ (by simpa using ih) (Or.inr (Or.inl ⟨p, r, rfl, Or.inl (by simp)⟩))
    | @cr p r q _ ih => exact hOk [(t, r, q)] _ _ _ (by simpa using ih) (Or.inr (Or.inl ⟨p, r, rfl, Or.inr (by simp)⟩))
    | @w x q _ ih => exact hOk [(t, x, q)] _ _ _ (by simpa using ih) (Or.inr (Or.inr (Or.inl ⟨x, rfl, by simp⟩)))
    | @n m q h1 _ ih => exact hOk [(t, m, q)] _ _ _ (by simpa using ih) (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, h1, by simp⟩))))
    | @p1 π d s q h1 _ ih => exact hOk [(t, π, q)] _ _ _ (by simpa using ih) (Or.inr (Or.inr (Or.inr (Or.inr ⟨π, d, s, rfl, h1, Or.inl (by simp)⟩))))
    | @p2 π d s q h1 _ ih => exact hOk [(t, d, q)] _ _ _ (by simpa using ih) (Or.inr (Or.inr (Or.inr (Or.inr ⟨π, d, s, rfl, h1, Or.inr (Or.inl (by simp))⟩))))
    | @p3 π d s q h1 _ ih => exact hOk [(t, s, q)] _ _ _ (by simpa using ih) (Or.inr (Or.inr (Or.inr (Or.inr ⟨π, d, s, rfl, h1, Or.inr (Or.inr (by simp))⟩))))
theorem sbR_iff {t : Tt} (ht : t.isP) (htL : Lg B β t) : ∀ {x q : Tt}, Lg B β x → (SbR t x q ↔ q ∈ sbL B (ev B t) x) := by
  intro x
  induction x with
  | oo => intro q _; exact ⟨fun h => (by cases h with | h h1 => exact absurd h1 id), fun h => by simp [sbL] at h⟩
  | kk => intro q _; exact ⟨fun h => (by cases h with | h h1 => exact absurd h1 id), fun h => by simp [sbL] at h⟩
  | cons p r i1 i2 =>
    intro q hx
    rw [sbL, List.mem_append, ← i1 hx.2.1, ← i2 hx.2.2.2.1]
    exact ⟨fun h => (by cases h with | h h1 => exact absurd h1 id | cl h => exact Or.inl h | cr h => exact Or.inr h), fun h => h.elim .cl .cr⟩
  | w x ih =>
    intro q hx
    rw [sbL, ← ih hx.2.1]
    exact ⟨fun h => (by cases h with | h h1 => exact absurd h1 id | w h => exact h), .w⟩
  | nx m ih =>
    intro q hx
    have e := lt_ok (B := B) hx htL (Or.inr ⟨trivial, ht⟩)
    rw [sbL]
    split_ifs with h0
    · exact ⟨fun h => (by cases h with | h _ h1 => exact absurd (e.2 h0) h1 | n h1 => exact absurd (e.2 h0) h1), fun h => by simp at h⟩
    · rw [List.mem_cons, ← ih hx.2.1]
      have h0' := fun h => h0 (e.1 h)
      exact ⟨fun h => (by cases h with | h _ h1 => exact Or.inl rfl | n _ h => exact Or.inr h), fun h => (by rcases h with rfl | h; exacts [.h trivial h0', .n h0' h])⟩
  | ps π d s i1 i2 i3 =>
    intro q hx
    have h' := lg_ps.1 hx
    have e := lt_ok (B := B) hx htL (Or.inr ⟨trivial, ht⟩)
    rw [sbL]
    split_ifs with h0
    · exact ⟨fun h => (by cases h with | h _ h1 => exact absurd (e.2 h0) h1 | p1 h1 => exact absurd (e.2 h0) h1 | p2 h1 => exact absurd (e.2 h0) h1 | p3 h1 => exact absurd (e.2 h0) h1), fun h => by simp at h⟩
    · rw [List.mem_cons, List.mem_append, List.mem_append, ← i1 h'.pL, ← i2 h'.dL, ← i3 h'.sL]
      have h0' := fun h => h0 (e.1 h)
      exact ⟨fun h => (by cases h with | h _ h1 => exact Or.inl rfl | p1 _ h => exact Or.inr (Or.inl (Or.inl h)) | p2 _ h => exact Or.inr (Or.inl (Or.inr h)) | p3 _ h => exact Or.inr (Or.inr h)),
        fun h => (by rcases h with rfl | (h | h) | h; exacts [.h trivial h0', .p1 h0' h, .p2 h0' h, .p3 h0' h])⟩
theorem crR_iff {t : Tt} (ht : t.isP) (htL : Lg B β t) : ∀ {x q : Tt}, Lg B β x → (CrR t x q ↔ q ∈ crL B (ev B t) x) := by
  intro x
  induction x with
  | oo => intro q _; exact ⟨fun h => (by cases h with | h h1 => exact absurd h1 id), fun h => by simp [crL] at h⟩
  | kk => intro q _; exact ⟨fun h => (by cases h with | h h1 => exact absurd h1 id), fun h => by simp [crL] at h⟩
  | cons p r i1 i2 =>
    intro q hx
    rw [crL, List.mem_append, ← i1 hx.2.1, ← i2 hx.2.2.2.1]
    exact ⟨fun h => (by cases h with | h h1 => exact absurd h1 id | cl h => exact Or.inl h | cr h => exact Or.inr h), fun h => h.elim .cl .cr⟩
  | w x ih =>
    intro q hx
    rw [crL, ← ih hx.2.1]
    exact ⟨fun h => (by cases h with | h h1 => exact absurd h1 id | w h => exact h), .w⟩
  | nx m ih =>
    intro q hx
    have e := lt_ok (B := B) hx htL (Or.inr ⟨trivial, ht⟩)
    rw [crL]
    split_ifs with h0
    · rw [List.mem_singleton]
      exact ⟨fun h => (by cases h with | h _ h1 => rfl | n h1 => exact absurd (e.2 h0) h1), fun h => (by subst h; exact .h trivial (e.2 h0))⟩
    · rw [← ih hx.2.1]
      have h0' := fun h => h0 (e.1 h)
      exact ⟨fun h => (by cases h with | h _ h1 => exact absurd h1 h0' | n _ h => exact h), fun h => .n h0' h⟩
  | ps π d s i1 i2 i3 =>
    intro q hx
    have h' := lg_ps.1 hx
    have e := lt_ok (B := B) hx htL (Or.inr ⟨trivial, ht⟩)
    rw [crL]
    split_ifs with h0
    · rw [List.mem_singleton]
      exact ⟨fun h => (by cases h with | h _ h1 => rfl | p1 h1 => exact absurd (e.2 h0) h1 | p2 h1 => exact absurd (e.2 h0) h1 | p3 h1 => exact absurd (e.2 h0) h1), fun h => (by subst h; exact .h trivial (e.2 h0))⟩
    · rw [List.mem_append, List.mem_append, ← i1 h'.pL, ← i2 h'.dL, ← i3 h'.sL]
      have h0' := fun h => h0 (e.1 h)
      exact ⟨fun h => (by cases h with | h _ h1 => exact absurd h1 h0' | p1 _ h => exact Or.inl (Or.inl h) | p2 _ h => exact Or.inl (Or.inr h) | p3 _ h => exact Or.inr h),
        fun h => (by rcases h with (h | h) | h; exacts [.p1 h0' h, .p2 h0' h, .p3 h0' h])⟩
/-- `x` is built over `t` with stages `< c`. -/
def HsT (t x c : Tt) : Prop := ∀ q, SbR t x q → ∀ σ m b, q = ps σ m b → Lt' b c
theorem dc_HsT : Dc 3 fun v => HsT (v 0) (v 1) (v 2) := by unfold HsT; dr [dc_sbR, dc_lt]
theorem hsT_iff {t x c : Tt} (ht : t.isP) (htL : Lg B β t) (hx : Lg B β x) (hc : c.isO) (hcL : Lg B β c) : HsT t x c ↔ ev B x ∈ H N B.K (Own.st (ev B c) 0) (Iio (ev B t)) := by
  rw [hu hx]
  constructor
  · intro h π d s h1
    have h2 := lg_ps.1 (sbL_L hx h1).2.1
    exact Own.st_lt.2 (Or.inl ((lt_ok h2.sL hcL (Or.inl ⟨h2.sO, hc⟩)).1 (h _ ((sbR_iff ht htL hx).2 h1) _ _ _ rfl)))
  · rintro h _ h1 σ m b rfl
    have h1' := (sbR_iff ht htL hx).1 h1
    have h2 := lg_ps.1 (sbL_L hx h1').2.1
    rcases Own.st_lt.1 (h _ _ _ h1') with h3 | ⟨_, h3⟩
    exacts [(lt_ok h2.sL hcL (Or.inl ⟨h2.sO, hc⟩)).2 h3, absurd h3 (Ordinal.not_lt_zero _)]

/-! ## The rules for legal terms -/
def CdR (q : Tt) : Prop := (∃ m, q = nx m) ∨ ∃ π d s, q = ps π d s ∧ ¬ ∃ m, π = nx m
def RgR (π : Tt) : Prop := π = kk ∨ (∃ m, π = nx m) ∨ ∃ σ m b, π = ps σ m b ∧ ¬ m = oo
def PsR (N : ℕ) (π d s : Tt) : Prop := RgR π ∧ HsT π π s ∧ HsT π s s ∧ ∃ ζ, VS N ζ d ∧ AdT N ζ π s ∧ ∀ c, CfR ζ c → ¬ Lt' s c ∧ HsT π c c ∧ HsT π c s
theorem dc_CdR : Dc 1 fun v => CdR (v 0) := by unfold CdR; dr []
theorem dc_RgR : Dc 1 fun v => RgR (v 0) := by unfold RgR; dr []
theorem dc_PsR : Dc 3 fun v => PsR N (v 0) (v 1) (v 2) := by
  unfold PsR
  repeat' first | exact Dc.s2 (R := VS N) dc_VS _ _ | exact Dc.s3 (R := AdT N) dc_AdT _ _ _ | dt dc_RgR | dt dc_HsT | dt dc_cf | dt dc_lt | dr1
theorem cdR_iff {q : Tt} (hq : q.isC) (hL : Lg B β q) : CdR q ↔ IsCd (ev B q) := by
  cases q with
  | nx m => exact ⟨fun _ => cd_nx m, fun _ => Or.inl ⟨m, rfl⟩⟩
  | ps π d s => rw [cd_ps (lg_ps.1 hL)]; simp [CdR]
  | _ => exact absurd hq id
theorem nu_oo {d : Tt} (hO : d.isO) (hd : Lg B β d) (hv : Vq B (ev B d)) : (∃ i, nu B d i ≠ .nil) ↔ ¬ d = oo := by
  constructor
  · rintro ⟨i, h⟩ rfl
    apply h; show dc B 0 i = _; rw [dc_zero]
  · intro h
    by_contra h1; push_neg at h1
    cases d with
    | oo => exact h rfl
    | cons p r => exact no_key hO hd hv (fun i _ _ => h1 i) (Or.inl rfl)
    | _ => exact absurd hO id
theorem rgR_iff {π : Tt} (hq : π.isP) (hL : Lg B β π) : RgR π ↔ RegK B.K (ev B π) := by
  cases π with
  | kk => exact ⟨fun _ => ⟨B.rg, le_rfl⟩, fun _ => Or.inl rfl⟩
  | w x => exact ⟨fun h => by simp [RgR] at h, fun h => absurd h.2 (not_le.2 (ev_wK hL))⟩
  | nx m => exact ⟨fun _ => ⟨rg_nxt _, (ev_C (p := nx m) trivial hL).le⟩, fun _ => Or.inr (Or.inl ⟨m, rfl⟩)⟩
  | ps σ m b => have h := lg_ps.1 hL; rw [rg_ps h, nu_oo h.dO h.dL h.vq]; simp [RgR]
  | _ => exact absurd hq id
theorem psR_iff {π d s : Tt} (hp : π.isP) (hπ : Lg B β π) (hdO : d.isO) (hd : Lg B β d) (hsO : s.isO) (hs : Lg B β s) : PsR N π d s ↔
    RegK B.K (ev B π) ∧ Vq B (ev B d) ∧ AdmK N B.K (ev B π) (nu B d) (ev B s) ∧ psi N B.K (ev B π) (nu B d) (ev B s) < ev B π := by
  have h3 := B.h3
  constructor
  · rintro ⟨h1, h2, h4, ζ, h5, h6, h7⟩
    have hr := (rgR_iff hp hπ).1 h1
    obtain ⟨v1, v2, v3, v4⟩ := vs_ok h5 hd
    have hcf : ∀ c, c ∈ cfs N (nu B d) → ∃ e, CfR ζ e ∧ ev B e = c := by
      rintro c ⟨i, hi, hi', hc⟩
      rw [v3] at hc
      obtain ⟨e, he, h⟩ := (cf_dgv (v2 i) c).1 hc
      exact ⟨e, (sq_cf h5.1).2 ⟨i, he⟩, h⟩
    have hc1 : ∀ i, 2 ≤ i → i < N → ∀ c ∈ (nu B d i).cf, Zz B.K ≤ c ∧ c ≤ ev B s := by
      intro i hi hi' c hc
      obtain ⟨e, he, rfl⟩ := hcf c ⟨i, hi, hi', hc⟩
      obtain ⟨e1, e2, e3⟩ := v4 e he
      exact ⟨e3, not_lt.1 fun h => (h7 e he).1 ((lt_ok hs e2 (Or.inl ⟨hsO, e1⟩)).2 h)⟩
    have hA : AdmK N B.K (ev B π) (nu B d) (ev B s) := by
      rcases h6 with h6 | ⟨rfl, h6⟩ | ⟨σ, m, b, μ, rfl, g1, g2, g3⟩
      · refine .nil hc1 fun i hi hi' => ?_
        rw [v3]; exact (oo_iff (v2 i)).1 (h6 i hi')
      · refine .top hc1 ?_
        have := (topT_iff v2 hsO hs).1 h6; rwa [← v3] at this
      · have h := lg_ps.1 hπ
        obtain ⟨u1, u2, u3, u4⟩ := vs_ok g2 h.dL
        refine .step hc1 ((lt_ok h.sL hs (Or.inl ⟨h.sO, hsO⟩)).1 g1) h.rg h.ad rfl h.lt ?_
        have := (rulT_iff u2 v2 hsO hs).1 g3
        rw [← u3, ← v3] at this; exact this
    refine ⟨hr, v1, hA, ps_ok hr hA ((hsT_iff hp hπ hπ hsO hs).1 h2) ((hsT_iff hp hπ hs hsO hs).1 h4) fun c hc => ?_⟩
    obtain ⟨e, he, rfl⟩ := hcf c hc
    obtain ⟨e1, e2, e3⟩ := v4 e he
    obtain ⟨_, j1, j2⟩ := h7 e he
    exact ⟨(hsT_iff hp hπ e2 hsO hs).1 j2, (hsT_iff hp hπ e2 e1 e2).1 j1⟩
  · rintro ⟨h1, h2, h4, h5⟩
    -- with a larger bound for stages this is a legal collapse
    have hP : PsL B (max β (Order.succ (ev B s))) π d s := by
      have m := fun {x} => Lg.mono (B := B) (x := x) (le_max_left β (Order.succ (ev B s)))
      exact ⟨hp, m hπ, hdO, m hd, hsO, m hs, h1, h2, h4, h5, (Order.lt_succ _).trans_le (le_max_right _ _)⟩
    obtain ⟨n1, n2, n3⟩ := ps_nec hP
    obtain ⟨ζ, hζ⟩ := vs_ex hdO hd h2
    obtain ⟨v1, v2, v3, v4⟩ := vs_ok hζ hd
    refine ⟨(rgR_iff hp hπ).2 h1, (hsT_iff hp hπ hπ hsO hs).2 n1, (hsT_iff hp hπ hs hsO hs).2 n2, ζ, hζ, ?_, fun c hc => ?_⟩
    · have nl : Own.Nil N (nu B d) → ∀ i, i < N → ∃ o, o = oo ∧ o = cp N ζ i := fun h i hi => (oo_iff (v2 i)).2 (by
        by_cases h6 : 2 ≤ i
        · have := h i h6 hi; rwa [v3] at this
        · show dgv B (sqT (N - 2) ζ i) = _; rw [sqT_out (by omega)]; rfl)
      cases π with
      | kk =>
        rcases rul_K hP with h | h
        · exact Or.inl (nl h)
        · refine Or.inr (Or.inl ⟨rfl, (topT_iff v2 hsO hs).2 ?_⟩); rwa [v3] at h
      | nx m => exact Or.inl (nl (rul_nx hP))
      | ps σ m b =>
        rcases rul_of hP with h | h
        · exact Or.inl (nl h)
        · have hπ' := lg_ps.1 hπ
          obtain ⟨μ, hμ⟩ := vs_ex hπ'.dO hπ'.dL hπ'.vq
          obtain ⟨u1, u2, u3, u4⟩ := vs_ok hμ hπ'.dL
          refine Or.inr (Or.inr ⟨σ, m, b, μ, rfl, ?_, hμ, (rulT_iff u2 v2 hsO hs).2 ?_⟩)
          · refine (lt_ok hπ'.sL hs (Or.inl ⟨hπ'.sO, hsO⟩)).2 (hP.stg (π' := σ) (d' := m) (s' := b) (Or.inl rfl) ?_)
            exact (sb_ar (q := ps σ m b) trivial (not_lt.2 hP.lt.le)).2 (Or.inl rfl)
          · rw [u3, v3] at h; exact h
      | w x => exact absurd h1.2 (not_le.2 (ev_wK hπ))
      | _ => exact absurd hp id
    · obtain ⟨e1, e2, e3⟩ := v4 c hc
      obtain ⟨i, hi⟩ := (sq_cf hζ.1).1 hc
      have hi2 : 2 ≤ i ∧ i < N := by by_contra h; rw [show sqT (N - 2) ζ i = oo from sqT_out (n := N - 2) (i := i) (by omega)] at hi; exact cfR_oo hi
      have hm : ev B c ∈ (nu B d i).cf := by rw [v3]; exact (cf_dgv (v2 i) _).2 ⟨c, hi, rfl⟩
      obtain ⟨j1, j2⟩ := n3 _ ⟨i, hi2.1, hi2.2, hm⟩
      exact ⟨fun h => absurd (h4.cf i hi2.1 hi2.2 _ hm).2 (not_le.2 ((lt_ok hs e2 (Or.inl ⟨hsO, e1⟩)).1 h)), (hsT_iff hp hπ e2 e1 e2).2 j2, (hsT_iff hp hπ e2 hsO hs).2 j1⟩
/-- **Legal terms are definable.** -/
theorem dc_Lg {bT : Tt} {γ : Ordinal.{0}} (hb : bT.isO) (hbL : Lg B γ bT) (e : ev B bT = β) (hγ : β ≤ γ) : Dc 1 fun v => Lg B β (v 0) := by
  have mn : ∀ {x}, Lg B β x → Lg B γ x := fun h => h.mono hγ
  refine ind1 (fun S x => x = oo ∨ x = kk ∨ (∃ p r, x = cons p r ∧ p.isP ∧ S p ∧ r.isO ∧ S r ∧ ∀ q r', r = cons q r' → ¬ Lt' p q) ∨
    (∃ y, x = Tt.w y ∧ y.isO ∧ S y ∧ ∃ z, z = cons kk oo ∧ Lt' z y) ∨ (∃ m, x = nx m ∧ (m = oo ∨ ∃ q, m = cons q oo ∧ q.isC ∧ S m ∧ CdR q)) ∨
    ∃ π d s, x = ps π d s ∧ (π.isP ∧ S π) ∧ (d.isO ∧ S d) ∧ (s.isO ∧ S s) ∧ (∃ z, z = bT ∧ Lt' s z) ∧ PsR N π d s) ?_ ?_ ?_ ?_
  · repeat' first | exact Dr.con _ _ | exact Dr.sgl _ _ | exact Dr.S1 _ | exact dc_isP.s1 _ | exact dc_isO.s1 _ | exact dc_isC.s1 _ | exact Dc.s3 (R := PsR N) dc_PsR _ _ _ | dt dc_CdR | dt dc_lt | dr1
  · rintro S S' h x (h1 | h1 | ⟨p, r, h1, h2, h3, h4, h5, h6⟩ | ⟨y, h1, h2, h3, h4⟩ | ⟨m, h1, h2⟩ | ⟨π, d, s, h1, h2, h3, h4, h5⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨p, r, h1, h2, h _ h3, h4, h _ h5, h6⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨y, h1, h2, h _ h3, h4⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, h1, h2.imp_right fun ⟨q, g1, g2, g3, g4⟩ => ⟨q, g1, g2, h _ g3, g4⟩⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨π, d, s, h1, ⟨h2.1, h _ h2.2⟩, ⟨h3.1, h _ h3.2⟩, ⟨h4.1, h _ h4.2⟩, h5⟩))))
  · rintro x (rfl | rfl | ⟨p, r, rfl, h2, h3, h4, h5, h6⟩ | ⟨y, rfl, h2, h3, _, rfl, h4⟩ | ⟨m, rfl, h2⟩ | ⟨π, d, s, rfl, ⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, ⟨_, rfl, h7⟩, h8⟩)
    · trivial
    · trivial
    · refine lgc h2 h3 h4 h5 fun a ha => ?_
      cases r with
      | oo => exact absurd ha id
      | cons q r' =>
        have h7 := h6 q r' rfl
        rw [lt_ok h3 h5.2.1 (Or.inr ⟨h2, h5.1⟩), not_lt] at h7
        rcases ha with rfl | ha
        exacts [h7, (h5.2.2.2.2 a ha).trans h7]
      | _ => exact absurd h4 id
    · refine ⟨h2, h3, ?_⟩
      have := (lt_ok (lg_one (p := kk) trivial trivial) h3 (Or.inl ⟨trivial, h2⟩)).1 h4
      rwa [ev_one] at this
    · rcases h2 with rfl | ⟨q, rfl, g1, g2, g3⟩
      · exact ⟨trivial, trivial, Kpos B, Or.inl rfl⟩
      · replace g2 := g2.2.1
        exact ⟨trivial, lg_one g1.isP g2, by rw [ev_one]; exact ev_C g1 g2, Or.inr ⟨q, rfl, g1, (cdR_iff g1 g2).1 g3⟩⟩
    · obtain ⟨g1, g2, g3, g4⟩ := (psR_iff h1 h2 h3 h4 h5 h6).1 h8
      exact lg_ps.2 ⟨h1, h2, h3, h4, h5, h6, g1, g2, g3, g4, by have := (lt_ok (mn h6) hbL (Or.inl ⟨h5, hb⟩)).1 h7; rwa [e] at this⟩
  · intro Ok hOk x
    induction x with
    | oo => exact fun _ => hOk [] _ (by simp) (Or.inl rfl)
    | kk => exact fun _ => hOk [] _ (by simp) (Or.inr (Or.inl rfl))
    | cons p r i1 i2 =>
      intro h
      refine hOk [p, r] _ (by simpa using ⟨i1 h.2.1, i2 h.2.2.2.1⟩) (Or.inr (Or.inr (Or.inl ⟨p, r, rfl, h.1, by simp, h.2.2.1, by simp, ?_⟩)))
      rintro q r' rfl h1
      exact absurd ((lt_ok h.2.1 h.2.2.2.1.2.1 (Or.inr ⟨h.1, h.2.2.2.1.1⟩)).1 h1) (not_lt.2 (h.2.2.2.2 q (Or.inl rfl)))
    | w y ih =>
      intro h
      refine hOk [y] _ (by simpa using ih h.2.1) (Or.inr (Or.inr (Or.inr (Or.inl ⟨y, rfl, h.1, by simp, _, rfl, ?_⟩))))
      rw [lt_ok (lg_one (p := kk) trivial trivial) h.2.1 (Or.inl ⟨trivial, h.1⟩), ev_one]; exact h.2.2
    | nx m ih =>
      intro h
      rcases h.2.2.2 with rfl | ⟨q, rfl, g1, g2⟩
      · exact hOk [] _ (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨oo, rfl, Or.inl rfl⟩)))))
      · refine hOk [cons q oo] _ (by simpa using ih h.2.1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, Or.inr ⟨q, rfl, g1, by simp, (cdR_iff g1 h.2.1.2.1).2 g2⟩⟩)))))
    | ps π d s i1 i2 i3 =>
      intro h
      have h' := lg_ps.1 h
      refine hOk [π, d, s] _ (by simpa using ⟨i1 h'.pL, i2 h'.dL, i3 h'.sL⟩) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨π, d, s, rfl, ⟨h'.pP, by simp⟩, ⟨h'.dO, by simp⟩, ⟨h'.sO, by simp⟩, ⟨_, rfl, ?_⟩, ?_⟩)))))
      · rw [lt_ok (mn h'.sL) hbL (Or.inl ⟨h'.sO, hb⟩), e]; exact h'.sb
      · exact (psR_iff h'.pP h'.pL h'.dO h'.dL h'.sO h'.sL).2 ⟨h'.rg, h'.vq, h'.ad, h'.lt⟩
end ROCF.Nt
end
