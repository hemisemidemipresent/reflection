import ReflectionOCF.LowerBound.Terms.Legality1

/-!
# Inductive relations on terms: insertion, codes of degrees, decompositions

All relations here are defined on all terms by finitely many rules, and are definable over `V_ω`. On legal terms they have the intended meaning.
-/
noncomputable section
open Ordinal Cardinal Set NaturalOps
namespace ROCF.Nt
open Own
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Tt

/-- Binary relations. -/
theorem ind2 {P : Tt → Tt → Prop} (Φ : (Tt → Tt → Prop) → Tt → Tt → Prop)
    (hd : Dr 2 fun s v => Φ (fun a b => S3 s a b a) (v 0) (v 1)) (mono : ∀ S S', (∀ a b, S a b → S' a b) → ∀ a b, Φ S a b → Φ S' a b)
    (snd : ∀ a b, Φ P a b → P a b)
    (cmp : ∀ Ok : Tt → Tt → Prop, (∀ (L : List (Tt × Tt)) a b, (∀ t ∈ L, Ok t.1 t.2) → Φ (fun a b => (a, b) ∈ L) a b → Ok a b) → ∀ a b, P a b → Ok a b) :
    Dc 2 fun v => P (v 0) (v 1) := by
  have h := ind3 (P := fun a b c => c = a ∧ P a b) (fun S a b c => c = a ∧ Φ (fun a b => S a b a) a b)
    ((Dr.eq 2 0).and ((hd.sb ![0, 1]).cg fun s v => Iff.rfl)) (fun S S' hS a b c h1 => ⟨h1.1, mono _ _ (fun a b => hS a b a) _ _ h1.2⟩)
    (fun a b c h1 => ⟨h1.1, snd _ _ (mono _ _ (fun _ _ h2 => h2.2) _ _ h1.2)⟩) fun Ok hOk a b c h1 => by
      obtain ⟨rfl, h1⟩ := h1
      refine cmp (fun a b => Ok a b a) (fun L a b hL hΦ => hOk (L.map fun t => (t.1, t.2, t.1)) a b a (fun t ht => ?_) ⟨rfl, ?_⟩) _ _ h1
      · obtain ⟨t, ht', rfl⟩ := List.mem_map.1 ht; exact hL t ht'
      · exact mono _ _ (fun a b h => List.mem_map.2 ⟨(a, b), h, rfl⟩) _ _ hΦ
  exact (h.sb ![0, 1, 0]).cg fun s v => by simp
theorem ind1 {P : Tt → Prop} (Φ : (Tt → Prop) → Tt → Prop)
    (hd : Dr 1 fun s v => Φ (fun a => S3 s a a a) (v 0)) (mono : ∀ S S', (∀ a, S a → S' a) → ∀ a, Φ S a → Φ S' a) (snd : ∀ a, Φ P a → P a)
    (cmp : ∀ Ok : Tt → Prop, (∀ (L : List Tt) a, (∀ t ∈ L, Ok t) → Φ (fun a => a ∈ L) a → Ok a) → ∀ a, P a → Ok a) : Dc 1 fun v => P (v 0) := by
  have h := ind2 (P := fun a b => b = a ∧ P a) (fun S a b => b = a ∧ Φ (fun a => S a a) a)
    ((Dr.eq 1 0).and ((hd.sb ![0]).cg fun s v => Iff.rfl)) (fun S S' hS a b h1 => ⟨h1.1, mono _ _ (fun a => hS a a) _ h1.2⟩)
    (fun a b h1 => ⟨h1.1, snd _ (mono _ _ (fun _ h2 => h2.2) _ h1.2)⟩) fun Ok hOk a b h1 => by
      obtain ⟨rfl, h1⟩ := h1
      refine cmp (fun a => Ok a a) (fun L a hL hΦ => hOk (L.map fun t => (t, t)) a a (fun t ht => ?_) ⟨rfl, ?_⟩) _ h1
      · obtain ⟨t, ht', rfl⟩ := List.mem_map.1 ht; exact hL t ht'
      · exact mono _ _ (fun a h => List.mem_map.2 ⟨a, h, rfl⟩) _ hΦ
  exact (h.sb ![0, 0]).cg fun s v => by simp
section
variable {k : ℕ}
theorem Dr.S1 (i : Fin k) : Dr k fun s v => (fun a => Nt.S3 s a a a) (v i) := Dr.S3 i i i
theorem Dr.S2 (i j : Fin k) : Dr k fun s v => (fun a b => Nt.S3 s a b a) (v i) (v j) := Dr.S3 i j i
theorem Dr.sgl (i j : Fin k) : Dr k fun s v => v i = Tt.cons (v j) Tt.oo :=
  (show Dr _ fun s v => ∃ o, o = Tt.oo ∧ v i = Tt.cons (v j) o from Dr.ex (R := fun s v o => o = Tt.oo ∧ v i = Tt.cons (v j) o) ((Dr.oo 0).and (Dr.cons i.succ j.succ 0))).cg fun s v => by simp
theorem dc_isP : Dc 1 fun v => (v 0).isP :=
  (show Dc 1 fun v => (v 0 = kk ∨ (∃ x, v 0 = w x)) ∨ isC' (v 0) by dr [dc_isC']).cg fun _ v => by
    rw [isC'_iff]; rcases v 0 with _ | _ | _ | _ | _ | _ <;> simp [isP, isC]
theorem dc_isC : Dc 1 fun v => (v 0).isC := dc_isC'.cg fun _ v => isC'_iff
theorem dc_isO : Dc 1 fun v => (v 0).isO :=
  (show Dc 1 fun v => (v 0 = oo ∨ (∃ p r, v 0 = cons p r)) by dr []).cg fun _ v => by rcases v 0 with _ | _ | _ | _ | _ | _ <;> simp [isO]
end

/-! ## Insertion -/
/-- `z` is `r` with the summand `p`. -/
inductive InsR (p : Tt) : Tt → Tt → Prop
  | oo : InsR p oo (cons p oo)
  | le {q r} : ¬ Lt' p q → InsR p (cons q r) (cons p (cons q r))
  | gt {q r z} : Lt' p q → InsR p r z → InsR p (cons q r) (cons q z)
theorem dc_ins : Dc 3 fun v => InsR (v 0) (v 1) (v 2) := by
  refine ind3 (fun S p r z => (r = oo ∧ z = cons p oo) ∨ (∃ q r', r = cons q r' ∧ ¬ Lt' p q ∧ z = cons p r) ∨ ∃ q r' z', r = cons q r' ∧ Lt' p q ∧ z = cons q z' ∧ S p r' z') ?_ ?_ ?_ ?_
  · repeat' first | exact Dr.sgl _ _ | dt dc_lt | dr1
  · rintro S S' h p r z (h1 | h1 | ⟨q, r', z', h1, h2, h3, h4⟩)
    exacts [Or.inl h1, Or.inr (Or.inl h1), Or.inr (Or.inr ⟨q, r', z', h1, h2, h3, h _ _ _ h4⟩)]
  · rintro p r z (⟨rfl, rfl⟩ | ⟨q, r', rfl, h2, rfl⟩ | ⟨q, r', z', rfl, h2, rfl, h4⟩)
    exacts [.oo, .le h2, .gt h2 h4]
  · intro Ok hOk p r z h
    induction h with
    | oo => exact hOk [] _ _ _ (by simp) (Or.inl ⟨rfl, rfl⟩)
    | le h1 => exact hOk [] _ _ _ (by simp) (Or.inr (Or.inl ⟨_, _, rfl, h1, rfl⟩))
    | @gt q r z h1 h2 ih => exact hOk [(p, r, z)] _ _ _ (by simpa using ih) (Or.inr (Or.inr ⟨q, r, z, rfl, h1, rfl, by simp⟩))

variable {N : ℕ} {B : Big N} {β : Ordinal.{0}}
theorem lgc {q r : Tt} (h1 : q.isP) (h2 : Lg B β q) (h3 : r.isO) (h4 : Lg B β r) (h5 : ∀ a, Mem a r → ev B a ≤ ev B q) : Lg B β (cons q r) := ⟨h1, h2, h3, h4, h5⟩
theorem ins_O {p r z : Tt} (h : InsR p r z) : r.isO ∧ z.isO := by cases h <;> exact ⟨trivial, trivial⟩
theorem ins_mem {p r z : Tt} (h : InsR p r z) : ∀ e, Mem e z ↔ e = p ∨ Mem e r := by
  induction h with
  | oo => exact fun e => Iff.rfl
  | le _ => exact fun e => Iff.rfl
  | gt _ _ ih => exact fun e => by simp only [Mem, ih]; tauto
theorem ins_back {p r z : Tt} (h : InsR p r z) (hz : Lg B β z) : p.isP ∧ Lg B β p ∧ Lg B β r ∧ ev B z = ev B p ♯ ev B r := by
  induction h with
  | oo => exact ⟨hz.1, hz.2.1, trivial, rfl⟩
  | le _ => exact ⟨hz.1, hz.2.1, hz.2.2.2.1, rfl⟩
  | gt h1 h2 ih =>
    obtain ⟨g1, g2, g3, g4⟩ := ih hz.2.2.2.1
    refine ⟨g1, g2, lgc hz.1 hz.2.1 (ins_O h2).1 g3 fun a ha => hz.2.2.2.2 a ((ins_mem h2 a).2 (Or.inr ha)), ?_⟩
    rw [ev, g4, ev, nadd_left_comm]
theorem ins_exR (p : Tt) (hp : p.isP) (hpL : Lg B β p) : ∀ {r : Tt}, r.isO → Lg B β r → ∃ z, InsR p r z ∧ Lg B β z ∧ ev B z = ev B p ♯ ev B r := by
  intro r
  induction r with
  | oo => intro _ _; exact ⟨_, .oo, lgc hp hpL trivial trivial fun a ha => absurd ha id, rfl⟩
  | cons q r _ ih =>
    intro _ hr
    by_cases h : Lt' p q
    · obtain ⟨z, h1, h2, h3⟩ := ih hr.2.2.1 hr.2.2.2.1
      refine ⟨_, .gt h h1, lgc hr.1 hr.2.1 (ins_O h1).2 h2 fun a ha => ?_, by rw [ev, h3, ev, nadd_left_comm]⟩
      rcases (ins_mem h1 a).1 ha with rfl | ha
      · exact ((lt_ok hpL hr.2.1 (Or.inr ⟨hp, hr.1⟩)).1 h).le
      · exact hr.2.2.2.2 a ha
    · refine ⟨_, .le h, lgc hp hpL trivial hr fun a ha => ?_, rfl⟩
      rw [lt_ok hpL hr.2.1 (Or.inr ⟨hp, hr.1⟩), not_lt] at h
      rcases ha with rfl | ha
      exacts [h, (hr.2.2.2.2 a ha).trans h]
  | _ => intro h; exact absurd h id

/-! ## Degrees as terms -/
/-- `Λ`-expressions as terms: `oo`, `ps x y c`. -/
def dgv (B : Big N) : Tt → Deg
  | ps x y c => .sn (dgv B x) (dgv B y) (ev B c)
  | _ => .nil
/-- Expressions with legal coefficients `≥ Z`. -/
def Dt (B : Big N) (β : Ordinal.{0}) : Tt → Prop
  | oo => True
  | ps x y c => Dt B β x ∧ Dt B β y ∧ c.isO ∧ Lg B β c ∧ Zz B.K ≤ ev B c
  | _ => False
theorem dgv_inj : ∀ {x y : Tt}, Dt B β x → Dt B β y → dgv B x = dgv B y → x = y := by
  intro x
  induction x with
  | oo => intro y _ hy h; cases y with | oo => rfl | ps _ _ _ => cases h | _ => exact absurd hy id
  | ps a b c i1 i2 _ =>
    intro y hx hy h
    cases y with
    | oo => cases h
    | ps a' b' c' => injection h with h1 h2 h3; rw [i1 hx.1 hy.1 h1, i2 hx.2.1 hy.2.1 h2, ev_inj hx.2.2.2.1 hy.2.2.2.1 hx.2.2.1 hy.2.2.1 h3]
    | _ => exact absurd hy id
  | _ => intro y h; exact absurd h id
theorem dgv_nil {x : Tt} (h : Dt B β x) : dgv B x = .nil ↔ x = oo := by
  cases x with
  | oo => simp [dgv]
  | ps _ _ _ => simp [dgv]
  | _ => exact absurd h id
/-- Hereditary coefficients. -/
inductive CfR : Tt → Tt → Prop
  | c {x y c} : CfR (ps x y c) c
  | l {x y c e} : CfR x e → CfR (ps x y c) e
  | r {x y c e} : CfR y e → CfR (ps x y c) e
  | cl {a b e} : CfR a e → CfR (cons a b) e
  | cr {a b e} : CfR b e → CfR (cons a b) e
theorem dc_cf : Dc 2 fun v => CfR (v 0) (v 1) := by
  refine ind2 (fun S x e => (∃ a b, x = ps a b e) ∨ (∃ a b c, x = ps a b c ∧ (S a e ∨ S b e)) ∨ ∃ a b, x = cons a b ∧ (S a e ∨ S b e)) ?_ ?_ ?_ ?_
  · repeat' first | exact Dr.S2 _ _ | dr1
  · rintro S S' h x e (h1 | ⟨a, b, c, h1, h2⟩ | ⟨a, b, h1, h2⟩)
    exacts [Or.inl h1, Or.inr (Or.inl ⟨a, b, c, h1, h2.imp (h _ _) (h _ _)⟩), Or.inr (Or.inr ⟨a, b, h1, h2.imp (h _ _) (h _ _)⟩)]
  · rintro x e (⟨a, b, rfl⟩ | ⟨a, b, c, rfl, h | h⟩ | ⟨a, b, rfl, h | h⟩)
    exacts [.c, .l h, .r h, .cl h, .cr h]
  · intro Ok hOk x e h
    induction h with
    | c => exact hOk [] _ _ (by simp) (Or.inl ⟨_, _, rfl⟩)
    | @l x y c e _ ih => exact hOk [(x, e)] _ _ (by simpa using ih) (Or.inr (Or.inl ⟨x, y, c, rfl, Or.inl (by simp)⟩))
    | @r x y c e _ ih => exact hOk [(y, e)] _ _ (by simpa using ih) (Or.inr (Or.inl ⟨x, y, c, rfl, Or.inr (by simp)⟩))
    | @cl x y e _ ih => exact hOk [(x, e)] _ _ (by simpa using ih) (Or.inr (Or.inr ⟨x, y, rfl, Or.inl (by simp)⟩))
    | @cr x y e _ ih => exact hOk [(y, e)] _ _ (by simpa using ih) (Or.inr (Or.inr ⟨x, y, rfl, Or.inr (by simp)⟩))
theorem cfR_ps {x y c e : Tt} : CfR (ps x y c) e ↔ e = c ∨ CfR x e ∨ CfR y e :=
  ⟨fun h => by cases h with | c => exact Or.inl rfl | l h => exact Or.inr (Or.inl h) | r h => exact Or.inr (Or.inr h),
    fun h => by rcases h with rfl | h | h; exacts [.c, .l h, .r h]⟩
theorem cfR_oo {e : Tt} : ¬ CfR oo e := fun h => by cases h
theorem cfR_cons {a b e : Tt} : CfR (cons a b) e ↔ CfR a e ∨ CfR b e :=
  ⟨fun h => by cases h with | cl h => exact Or.inl h | cr h => exact Or.inr h, fun h => by rcases h with h | h; exacts [.cl h, .cr h]⟩
theorem cf_dgv : ∀ {x : Tt}, Dt B β x → ∀ c, c ∈ (dgv B x).cf ↔ ∃ e, CfR x e ∧ ev B e = c := by
  intro x
  induction x with
  | oo => intro _ c; exact ⟨fun h => absurd h id, fun ⟨e, h, _⟩ => absurd h cfR_oo⟩
  | ps a b d i1 i2 _ =>
    intro h c
    show (c ∈ (dgv B a).cf ∨ c ∈ (dgv B b).cf) ∨ c = ev B d ↔ _
    rw [i1 h.1, i2 h.2.1]
    constructor
    · rintro ((⟨e, h1, h2⟩ | ⟨e, h1, h2⟩) | h1)
      exacts [⟨e, .l h1, h2⟩, ⟨e, .r h1, h2⟩, ⟨d, .c, h1.symm⟩]
    · rintro ⟨e, h1, h2⟩
      rcases cfR_ps.1 h1 with rfl | h1 | h1
      exacts [Or.inr h2.symm, Or.inl (Or.inl ⟨e, h1, h2⟩), Or.inl (Or.inr ⟨e, h1, h2⟩)]
  | _ => intro h; exact absurd h id
theorem cfR_L : ∀ {x e : Tt}, Dt B β x → CfR x e → e.isO ∧ Lg B β e ∧ Zz B.K ≤ ev B e := by
  intro x
  induction x with
  | oo => intro e _ h; exact absurd h cfR_oo
  | ps a b d i1 i2 _ =>
    intro e h h1
    rcases cfR_ps.1 h1 with rfl | h1 | h1
    exacts [h.2.2, i1 h.1 h1, i2 h.2.1 h1]
  | _ => intro e h; exact absurd h id
/-- Degrees with representable coefficients are represented. -/
theorem dgv_ex : ∀ {ξ : Deg}, Gd B ξ → (∀ c ∈ ξ.cf, Val B β c) → ∃ x, Dt B β x ∧ dgv B x = ξ
  | .nil, _, _ => ⟨oo, trivial, rfl⟩
  | .sn x y c, h, h' => by
    obtain ⟨x', h1, h2⟩ := dgv_ex (ξ := x) (fun d hd => h d (Or.inl (Or.inl hd))) fun d hd => h' d (Or.inl (Or.inl hd))
    obtain ⟨y', h3, h4⟩ := dgv_ex (ξ := y) (fun d hd => h d (Or.inl (Or.inr hd))) fun d hd => h' d (Or.inl (Or.inr hd))
    obtain ⟨c', h5, h6, h7⟩ := h' c (Or.inr rfl)
    exact ⟨ps x' y' c', ⟨h1, h3, h5, h6, h7 ▸ h c (Or.inr rfl)⟩, by rw [dgv, h2, h4, h7]⟩

/-! ## Codes of degrees -/
def KKT : Tt := cons kk (cons kk oo)
def ZT : Tt := w KKT
def rpT : ℕ → Tt
  | 0 => oo
  | j + 1 => cons kk (rpT j)
theorem rpT_ok : ∀ j, (rpT j).isO ∧ Lg B β (rpT j) ∧ ev B (rpT j) = rp B.K j ∧ ∀ a, Mem a (rpT j) → a = kk
  | 0 => ⟨trivial, trivial, rfl, fun a h => absurd h id⟩
  | j + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := rpT_ok j
    refine ⟨trivial, lgc trivial trivial h1 h2 fun a ha => by rw [h4 a ha], by rw [rpT, ev, h3, nadd_comm]; rfl, ?_⟩
    rintro a (rfl | ha)
    exacts [rfl, h4 a ha]
theorem KKT_ok : KKT.isO ∧ Lg B β KKT ∧ ev B KKT = B.K ♯ B.K :=
  ⟨trivial, lgc trivial trivial trivial (lg_one trivial trivial) (by rintro a (rfl | h); exacts [le_rfl, absurd h id]), by simp [KKT, ev]⟩
theorem ZT_ok : ZT.isP ∧ Lg B β ZT ∧ ev B ZT = Zz B.K := by
  obtain ⟨h1, h2, h3⟩ := KKT_ok (B := B) (β := β)
  exact ⟨trivial, ⟨h1, h2, by rw [h3]; exact B.K_KK⟩, by rw [ZT, ev, h3]; rfl⟩
/-- `lab j u`, for the term `r` of `K·j`. -/
def labT (r u : Tt) : Tt := w (cons (w u) r)
def labYT (r u : Tt) : Tt := w (cons (w u) (cons ZT r))
theorem labT_ok {j : ℕ} {u : Tt} (hO : u.isO) (hu : Lg B β u) (h : B.K < ev B u) : (labT (rpT j) u).isP ∧ Lg B β (labT (rpT j) u) ∧ ev B (labT (rpT j) u) = lab B.K j (ev B u) := by
  obtain ⟨h1, h2, h3, h4⟩ := rpT_ok (B := B) (β := β) j
  have h5 : Lg B β (w u) := ⟨hO, hu, h⟩
  refine ⟨trivial, ⟨trivial, lgc trivial h5 h1 h2 fun a ha => by rw [h4 a ha]; exact (ev_wK h5).le, (ev_wK h5).trans_le le_self_nadd⟩, ?_⟩
  rw [labT, ev, ev, ev, h3]; rfl
theorem labYT_ok {j : ℕ} {u : Tt} (hO : u.isO) (hu : Lg B β u) (h : B.K ♯ B.K ≤ ev B u) : (labYT (rpT j) u).isP ∧ Lg B β (labYT (rpT j) u) ∧ ev B (labYT (rpT j) u) = labY B.K j (ev B u) := by
  obtain ⟨h1, h2, h3, h4⟩ := rpT_ok (B := B) (β := β) j
  obtain ⟨z1, z2, z3⟩ := ZT_ok (B := B) (β := β)
  have h5 : Lg B β (w u) := ⟨hO, hu, B.K_KK.trans_le h⟩
  have h6 : Lg B β (cons ZT (rpT j)) := lgc z1 z2 h1 h2 fun a ha => by rw [h4 a ha, z3]; exact (K_Zz (Kpos B)).le
  have h7 : ev B ZT ≤ ev B (w u) := by rw [z3]; exact (opow_le_opow_iff_right one_lt_omega0).2 h
  refine ⟨trivial, ⟨trivial, lgc trivial h5 trivial h6 ?_, (ev_wK h5).trans_le le_self_nadd⟩, ?_⟩
  · rintro a (rfl | ha)
    exacts [h7, by rw [h4 a ha]; exact (ev_wK h5).le]
  · rw [labYT, ev, ev, ev, ev, h3, z3, ← nadd_assoc]; rfl
theorem labT_back {r u : Tt} (h : Lg B β (labT r u)) : u.isO ∧ Lg B β u ∧ B.K < ev B u := ⟨h.2.1.2.1.1, h.2.1.2.1.2.1, h.2.1.2.1.2.2⟩
theorem labYT_back {r u : Tt} (h : Lg B β (labYT r u)) : u.isO ∧ Lg B β u ∧ B.K < ev B u := ⟨h.2.1.2.1.1, h.2.1.2.1.2.1, h.2.1.2.1.2.2⟩
/-- The term of `K·(len x)`. -/
inductive RpR : Tt → Tt → Prop
  | oo : RpR oo oo
  | sn {x y c r} : RpR x r → RpR (ps x y c) (cons kk r)
theorem dc_rp : Dc 2 fun v => RpR (v 0) (v 1) := by
  refine ind2 (fun S x r => (x = oo ∧ r = oo) ∨ ∃ a b c r' o, x = ps a b c ∧ o = kk ∧ r = cons o r' ∧ S a r') ?_ ?_ ?_ ?_
  · repeat' first | exact Dr.S2 _ _ | dr1
  · rintro S S' h x e (h1 | ⟨a, b, c, r, o, h1, h2, h3, h4⟩)
    exacts [Or.inl h1, Or.inr ⟨a, b, c, r, o, h1, h2, h3, h _ _ h4⟩]
  · rintro x e (⟨rfl, rfl⟩ | ⟨a, b, c, r, _, rfl, rfl, rfl, h⟩)
    exacts [.oo, .sn h]
  · intro Ok hOk x e h
    induction h with
    | oo => exact hOk [] _ _ (by simp) (Or.inl ⟨rfl, rfl⟩)
    | @sn x y c r _ ih => exact hOk [(x, r)] _ _ (by simpa using ih) (Or.inr ⟨x, y, c, r, kk, rfl, rfl, rfl, by simp⟩)
theorem rpR_ok {x r : Tt} (h : RpR x r) : r = rpT (len (dgv B x)) := by
  induction h with
  | oo => rfl
  | sn _ ih => rw [ih]; rfl
theorem rpR_ex : ∀ {x : Tt}, Dt B β x → ∃ r, RpR x r
  | oo, _ => ⟨_, .oo⟩
  | ps x y c, h => by obtain ⟨r, hr⟩ := rpR_ex h.1; exact ⟨_, .sn hr⟩
/-- `z` is the code of `ξ`. -/
inductive TcR : Tt → Tt → Prop
  | oo : TcR oo KKT
  | sn {x y c zx zy r z1 z} : TcR x zx → TcR y zy → RpR x r → InsR (labT r c) zx z1 → InsR (labYT r zy) z1 z → TcR (ps x y c) z
section
variable {k : ℕ}
theorem Dr.con (t : Tt) (i : Fin k) : Dr k fun _ v => v i = t := (dc_is t).s1 i
theorem dc_labT : Dc 3 fun v => v 2 = labT (v 0) (v 1) :=
  (show Dc 3 fun v => ∃ a b, a = w (v 1) ∧ b = cons a (v 0) ∧ v 2 = w b by dr []).cg fun _ v => by simp [labT]
theorem dc_labYT : Dc 3 fun v => v 2 = labYT (v 0) (v 1) :=
  (show Dc 3 fun v => ∃ a b z c, z = ZT ∧ a = w (v 1) ∧ c = cons z (v 0) ∧ b = cons a c ∧ v 2 = w b by
    repeat' first | exact Dr.con ZT _ | dr1).cg fun _ v => by simp [labYT]
theorem Dr.labT (i j l : Fin k) : Dr k fun _ v => v i = labT (v j) (v l) := Dc.s3 (R := fun a b c => c = Nt.labT a b) dc_labT j l i
theorem Dr.labYT (i j l : Fin k) : Dr k fun _ v => v i = labYT (v j) (v l) := Dc.s3 (R := fun a b c => c = Nt.labYT a b) dc_labYT j l i
end
theorem dc_tc : Dc 2 fun v => TcR (v 0) (v 1) := by
  refine ind2 (fun S x z => (x = oo ∧ z = KKT) ∨ ∃ a b c zx zy r z1 l l', x = ps a b c ∧ S a zx ∧ S b zy ∧ RpR a r ∧ l = labT r c ∧ l' = labYT r zy ∧ InsR l zx z1 ∧ InsR l' z1 z) ?_ ?_ ?_ ?_
  · repeat' first | exact Dr.con KKT _ | exact Dr.labT _ _ _ | exact Dr.labYT _ _ _ | exact Dr.S2 _ _ | dt dc_rp | dt dc_ins | dr1
  · rintro S S' h x e (h1 | ⟨a, b, c, zx, zy, r, z1, l, l', h1, h2, h3, h4⟩)
    exacts [Or.inl h1, Or.inr ⟨a, b, c, zx, zy, r, z1, l, l', h1, h _ _ h2, h _ _ h3, h4⟩]
  · rintro x e (⟨rfl, rfl⟩ | ⟨a, b, c, zx, zy, r, z1, _, _, rfl, h2, h3, h4, rfl, rfl, h5, h6⟩)
    exacts [.oo, .sn h2 h3 h4 h5 h6]
  · intro Ok hOk x e h
    induction h with
    | oo => exact hOk [] _ _ (by simp) (Or.inl ⟨rfl, rfl⟩)
    | @sn x y c zx zy r z1 z h1 h2 h3 h4 h5 i1 i2 =>
      exact hOk [(x, zx), (y, zy)] _ _ (by simpa using ⟨i1, i2⟩) (Or.inr ⟨x, y, c, zx, zy, r, z1, _, _, rfl, by simp, by simp, h3, rfl, rfl, h4, h5⟩)
/-- What is coded by a legal term is legal. -/
theorem tcR_back {x z : Tt} (h : TcR x z) (hz : Lg B β z) : z.isO ∧ ev B z = tc B.K (dgv B x) ∧ ∀ e, CfR x e → e.isO ∧ Lg B β e := by
  induction h with
  | oo => obtain ⟨h1, _, h3⟩ := KKT_ok (B := B) (β := β); exact ⟨h1, h3, fun e h => absurd h cfR_oo⟩
  | @sn x y c zx zy r z1 z h1 h2 h3 h4 h5 i1 i2 =>
    obtain ⟨g1, g2, g3, g4⟩ := ins_back h5 hz
    obtain ⟨g5, g6, g7, g8⟩ := ins_back h4 g3
    obtain ⟨j1, j2, j3⟩ := i1 g7
    obtain ⟨c1, c2, c3⟩ := labT_back g6
    obtain ⟨y1, y2, y3⟩ := labYT_back g2
    obtain ⟨j4, j5, j6⟩ := i2 y2
    obtain rfl := rpR_ok (B := B) h3
    refine ⟨(ins_O h5).2, ?_, fun e he => ?_⟩
    · rw [g4, g8, j2, (labT_ok c1 c2 c3).2.2, (labYT_ok y1 y2 (by rw [j5]; exact tc_ge _)).2.2, j5, dgv, tc]
      rw [nadd_comm (lab _ _ _), ← nadd_assoc, nadd_comm (labY _ _ _)]
    · rcases cfR_ps.1 he with rfl | he | he
      exacts [⟨c1, c2⟩, j3 e he, j6 e he]
theorem tcR_ex : ∀ {x : Tt}, Dt B β x → ∃ z, TcR x z ∧ Lg B β z ∧ z.isO ∧ ev B z = tc B.K (dgv B x)
  | oo, _ => by obtain ⟨h1, h2, h3⟩ := KKT_ok (B := B) (β := β); exact ⟨_, .oo, h2, h1, h3⟩
  | ps x y c, h => by
    obtain ⟨zx, h1, h2, h3, h4⟩ := tcR_ex h.1
    obtain ⟨zy, g1, g2, g3, g4⟩ := tcR_ex h.2.1
    obtain ⟨r, hr⟩ := rpR_ex h.1
    have e := rpR_ok (B := B) hr
    obtain ⟨c1, c2, _⟩ := labT_ok (j := len (dgv B x)) h.2.2.1 h.2.2.2.1 ((K_Zz (Kpos B)).trans_le h.2.2.2.2)
    obtain ⟨y1, y2, _⟩ := labYT_ok (j := len (dgv B x)) g3 g2 (by rw [g4]; exact tc_ge _)
    rw [← e] at c1 c2 y1 y2
    obtain ⟨z1, i1, i2, i3⟩ := ins_exR _ c1 c2 h3 h2
    obtain ⟨z, i4, i5, i6⟩ := ins_exR _ y1 y2 (ins_O i1).2 i2
    have ht := TcR.sn (c := c) h1 g1 hr i1 i4
    exact ⟨z, ht, i5, (ins_O i4).2, (tcR_back ht i5).2.1⟩
theorem tcR_fun {x z z' : Tt} (h : TcR x z) (h' : TcR x z') (hz : Lg B β z) (hz' : Lg B β z') : z = z' :=
  ev_inj hz hz' (tcR_back h hz).1 (tcR_back h' hz').1 ((tcR_back h hz).2.1.trans (tcR_back h' hz').2.1.symm)
/-- Coefficients `≥ Z`. -/
def Zc (x : Tt) : Prop := ∀ e, CfR x e → ¬ Lt' e (cons ZT oo)
theorem dc_Zc : Dc 1 fun v => Zc (v 0) :=
  (show Dc 1 fun v => ∀ e, CfR (v 0) e → ∀ z, z = cons ZT oo → ¬ Lt' e z by
    repeat' first | exact Dr.con (cons ZT oo) _ | dt dc_cf | dt dc_lt | dr1).cg fun _ v => by simp [Zc]
/-- Shape of expressions. -/
inductive Sh : Tt → Prop
  | oo : Sh oo
  | ps {x y c} : Sh x → Sh y → Sh (ps x y c)
theorem tcR_sh {x z : Tt} (h : TcR x z) : Sh x := by induction h with | oo => exact .oo | sn _ _ _ _ _ i1 i2 => exact .ps i1 i2
theorem dt_iff {x : Tt} : Dt B β x ↔ Sh x ∧ Zc x ∧ ∀ e, CfR x e → e.isO ∧ Lg B β e := by
  obtain ⟨z1, z2, z3⟩ := ZT_ok (B := B) (β := β)
  have hz : ∀ {e}, e.isO → Lg B β e → (¬ Lt' e (cons ZT oo) ↔ Zz B.K ≤ ev B e) := fun h1 h2 => by
    rw [lt_ok h2 (lg_one z1 z2) (Or.inl ⟨h1, trivial⟩), not_lt, ev_one, z3]
  constructor
  · intro h
    have hs : Sh x := by
      induction x with
      | oo => exact .oo
      | ps a b c i1 i2 _ => exact .ps (i1 h.1) (i2 h.2.1)
      | _ => exact absurd h id
    exact ⟨hs, fun e he => by obtain ⟨h1, h2, h3⟩ := cfR_L h he; exact (hz h1 h2).2 h3, fun e he => by obtain ⟨h1, h2, h3⟩ := cfR_L h he; exact ⟨h1, h2⟩⟩
  · rintro ⟨h1, h2, h3⟩
    induction h1 with
    | oo => trivial
    | ps _ _ i1 i2 =>
      obtain ⟨g1, g2⟩ := h3 _ .c
      exact ⟨i1 (fun e he => h2 e (.l he)) fun e he => h3 e (.l he), i2 (fun e he => h2 e (.r he)) fun e he => h3 e (.r he), g1, g2, (hz g1 g2).1 (h2 _ .c)⟩
end ROCF.Nt
end
