import ReflectionOCF.LowerBound.Levels

/-!
# The lower bound for all `N ≥ 3`

`level`: `KP + Π_N`-reflection proves transfinite induction along the countable terms with stages `< ω^…^(K+1)`, for each height. `lower_own`: the limit of the
function is at most `PTO N`. `exact_own`: they are equal.
-/
noncomputable section
open Ordinal Cardinal Set NaturalOps
namespace ROCF.Nt
open Own
open Lb (Hf Ef im1 im2 im3 I1 I2 I3 ef_ext Un In)
open Ln (Fms imR Fl)
open Fml
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
open Tt
variable {N : ℕ} {B : Big N} {β : Ordinal.{0}}

/-- The code of `m` is below the code of `nx m`. -/
theorem nx_dn (m : Tt) : ∃ u, Ef (cH m) u ∧ Ef u (cH (nx m)) := by
  obtain ⟨_, ⟨t, h1, h2⟩, _⟩ := Lb.cB_nd (tg 3) (cT m)
  exact ⟨t, (h2 _).2 (Or.inr rfl), h1⟩
/-- `x < y < Ω`. -/
def LO (F : Fms) (n : ℕ) (N : Type) (E : N → N → Prop) (a b : N) (lo : Fml 2) : Prop := ∀ x y, Sat E lo ![x, y] →
  F.TT E y ∧ (F.RR n E a b).lt x y ∧ (F.RR n E a b).Bd n x ∧ (F.RR n E a b).Bd n y
theorem un_LO (F : Fms) (n : ℕ) (lo : Fml 2) : Un 2 fun N E v => LO F n N E (v 0) (v 1) lo := by
  simp only [LO, Fms.TT, Fms.RR]
  ug
/-- Countable terms. -/
abbrev Xn (B : Big N) (n0 : ℕ) : Type := {x : TT B (tow B n0) // ev B x.1 < Om1}
def rn (B : Big N) (n0 : ℕ) (x y : Xn B n0) : Prop := ev B x.1.1 < ev B y.1.1
instance (n0 : ℕ) : IsWellOrder (Xn B n0) (rn B n0) where
  trichotomous x y := (lt_trichotomy (ev B x.1.1) (ev B y.1.1)).imp_right (Or.imp_left fun h => Subtype.ext (T_eq h))
  trans x y z h h' := lt_trans (α := Ordinal) h h'
  wf := InvImage.wf (fun x : Xn B n0 => ev B x.1.1) Ordinal.lt_wf
def omT : Tt := cons (nx oo) oo
theorem omT_ok : omT.isO ∧ Lg B β omT ∧ ev B omT = Om1 := by
  have h : Lg B β (nx oo) := ⟨trivial, trivial, Kpos B, Or.inl rfl⟩
  exact ⟨trivial, lg_one (p := nx oo) trivial h, ev_one _⟩
/-- `1` is a value. -/
theorem val_one {n0 : ℕ} (h0 : 1 ≤ n0) : Val B (tow B n0) 1 := by
  refine den_hull (s0 := Own.st (tow B n0) 0) (X := Iio 0) (fun x hx => absurd hx (Ordinal.not_lt_zero _)) (fun b e h => (Own.st_lt.1 h).elim id fun h => absurd h.2 (Ordinal.not_lt_zero _)) ?_
  have := h_powA (N := N) B.rg (fun x hx => B.nx hx) (comp_Iio 0).le (st0_le (tow_K B n0).le) (h_zero (K := B.K) (N := N) (s := Own.st (tow B n0) 0) (X := Iio 0))
  rwa [opow_zero] at this
/-- The data for one level. -/
theorem sent {n0 : ℕ} (h0 : 1 ≤ n0) : ∃ (A : Fml 0) (lo : Fml 2), SatIn HF A Fin.elim0 ∧ (∀ x y : Hf, Sat Ef lo ![x, y] ↔ ∃ a b : Xn B n0, x = cX a.1 ∧ y = cX b.1 ∧ rn B n0 a b) ∧
    ∀ (M : Type) (E : M → M → Prop), ModelKPRef E N → ∀ a, Sat (inner E a) A Fin.elim0 → TIat E a lo := by
  have h3 := B.h3
  let n := n0 + 2 * N + 6
  obtain ⟨ds, hds⟩ := ds_ex (B := B) (β := tow B n0) (n := n) (by omega)
  have hF := fg (B := B) (n0 := n0) (n := n) (by omega) hds
  obtain ⟨F, hT, hG, hR⟩ := fms_ex (B := B) (n := n) h0 ds
  have hL : Dc 1 fun v => Lg B (tow B n0) (v 0) := by
    obtain ⟨b, b1, b2, b3⟩ := tow_ex (B := B) h0 n0
    exact dc_Lg b1 b2 b3 le_rfl
  obtain ⟨o1, o2, o3⟩ := omT_ok (B := B) (β := tow B n0)
  obtain ⟨lo, hlo⟩ := mk2 hL (P := fun x y => ev B x.1 < ev B y.1 ∧ ev B y.1 < Om1) (r := fun x y => Lt' x y ∧ ∃ z, Is omT z ∧ Lt' y z)
    ((Dc.s2 dc_lt _ _).and (Dr.ex ((Dc.s1 (R := Is omT) (dc_is omT) _).and (Dc.s2 dc_lt _ _)))) fun x y => by
      simp only [Is, exists_eq_left]
      rw [lt_ok x.2.2 y.2.2 (Or.inl ⟨x.2.1, y.2.1⟩), lt_ok y.2.2 o2 (Or.inl ⟨y.2.1, o1⟩), o3]
  have omt : Om1 < tow B n := (B.nx B.rg.limit.pos).trans (tow_K B n)
  -- the sentence
  obtain ⟨A, hA⟩ := Un.ex (R := fun N' E _ x => ∃ y, Fl (F.TT E) (F.RR n E x y) (N - 2) n ∧ F.Wu n E x y ∧ LO F n N' E x y lo) (k := 0)
    (Un.ex (R := fun N' E v y => Fl (F.TT E) (F.RR n E (v 0) y) (N - 2) n ∧ F.Wu n E (v 0) y ∧ LO F n N' E (v 0) y lo)
      ((((Ln.un_fl F (N - 2) n).sb ![1, 0]).and (((Ln.un_wu F n).sb ![1, 0]).and ((un_LO F n lo).sb ![1, 0]))).cg fun N' E v => Iff.rfl))
  refine ⟨A, lo, ?_, fun x y => ?_, fun M E H a hS s hs hsa => ?_⟩
  · have h1 : Sat Ef A Fin.elim0 := by
      rw [hA]
      refine ⟨cX (RT n ds).kk, cX (RT n ds).z0, ?_, ?_, ?_⟩
      · rw [hR, show F.TT Ef = im1 cX (fun _ : TT B (tow B n0) => True) from funext fun x => propext (hT x)]
        exact (Fl.of_fg hF).im cX_inj
      · constructor
        · intro x hx
          obtain ⟨t, rfl, _⟩ := (hT x).1 hx
          exact ⟨cH (nxs t.1.sz oo), (hG _ _).2 ⟨t.1, _, rfl, rfl, t.2, oo, sz_iff.2 rfl⟩⟩
        · intro y x h m hm
          rw [hR] at h
          obtain ⟨u, t, rfl, rfl, h⟩ := h
          obtain ⟨t', m', e1, rfl, _, k, hk⟩ := (hG _ _).1 hm
          obtain rfl := cH_inj e1
          rw [sz_iff] at hk
          have h' : u.1.sz < t.1.sz := h
          have : t.1.sz = (u.1.sz + (t.1.sz - 1 - u.1.sz)) + 1 := by omega
          rw [this, nxs, nxs_add] at hk
          subst hk
          obtain ⟨w, w1, w2⟩ := nx_dn (nxs u.1.sz (nxs (t.1.sz - 1 - u.1.sz) k))
          exact ⟨_, w, w1, w2, (hG _ _).2 ⟨u.1, _, rfl, rfl, u.2, _, sz_iff.2 rfl⟩⟩
      · intro x y h
        obtain ⟨t, u, rfl, rfl, h1, h2⟩ := (hlo _ _).1 h
        rw [hR]
        exact ⟨(hT _).2 ⟨u, rfl, trivial⟩, ⟨t, u, rfl, rfl, h1⟩, ⟨t, rfl, le_rfl, (h1.trans h2).trans omt⟩, u, rfl, le_rfl, h2.trans omt⟩
    rw [Lb.sat_hf] at h1
    rwa [show (fun i => Hf.e ((Fin.elim0 : Fin 0 → Hf) i)) = Fin.elim0 from funext fun i => i.elim0] at h1
  · rw [hlo]
    constructor
    · rintro ⟨t, u, rfl, rfl, h1, h2⟩; exact ⟨⟨t, h1.trans h2⟩, ⟨u, h2⟩, rfl, rfl, h1⟩
    · rintro ⟨t, u, rfl, rfl, h⟩; exact ⟨t.1, u.1, rfl, rfl, h, u.2⟩
  · rw [hA] at hS
    obtain ⟨a1, b1, F1, W, U⟩ := hS
    exact Ln.least_F (L := N - 2) (by rwa [show N - 2 + 2 = N by omega]) (by omega) F n F1 W lo U s hs hsa
theorem oX (n0 : ℕ) : ∃ z o : Xn B (n0 + 1), z.1.1 = oo ∧ rn B (n0 + 1) z o := by
  obtain ⟨t, h1, h2, h3⟩ := val_one (B := B) (n0 := n0 + 1) (by omega)
  have h4 : (1 : Ordinal.{0}) < Om1 := (rg_nxt 0).limit.one_lt
  exact ⟨⟨⟨oo, trivial, trivial⟩, (rg_nxt 0).limit.pos⟩, ⟨⟨t, h1, h2⟩, by rw [h3]; exact h4⟩, rfl, by show (0 : Ordinal) < ev B t; rw [h3]; exact zero_lt_one⟩
/-- **Each level**: `KP + Π_N`-reflection proves transfinite induction for countable terms with stages below the height. -/
theorem level (n0 : ℕ) : Ordinal.type (rn B (n0 + 1)) ≤ PTO N := by
  obtain ⟨A, lo, h1, h2, h3⟩ := sent (B := B) (n0 := n0 + 1) (by omega)
  let c : Xn B (n0 + 1) → HF := fun a => Hf.e (cX a.1)
  have c_inj : Function.Injective c := fun a b h => Subtype.ext (cX_inj (Hf.e.injective h))
  have hr : ∀ {x y : HF}, relHF lo x y ↔ ∃ a b, x = c a ∧ y = c b ∧ rn B (n0 + 1) a b := by
    intro x y
    have e1 : relHF lo x y ↔ Sat Ef lo ![Hf.e.symm x, Hf.e.symm y] := by
      rw [Lb.sat_hf]
      refine iff_of_eq (congrArg (SatIn HF lo) ?_)
      funext i; fin_cases i
      · exact (Hf.e.apply_symm_apply x).symm
      · exact (Hf.e.apply_symm_apply y).symm
    rw [e1, h2]
    exact exists_congr fun a => exists_congr fun b => and_congr (Hf.e.symm_apply_eq) (and_congr_left' Hf.e.symm_apply_eq)
  have hf : ∀ {x : HF}, x ∈ Fld lo ↔ ∃ a, x = c a := by
    intro x
    constructor
    · rintro ⟨y, h | h⟩ <;> obtain ⟨a, b, h1, h2, _⟩ := hr.1 h
      exacts [⟨a, h1⟩, ⟨b, h2⟩]
    · rintro ⟨a, rfl⟩
      obtain ⟨z, o, hz, hzo⟩ := oX (B := B) n0
      by_cases ha : a = z
      · subst ha; exact ⟨_, Or.inl (hr.2 ⟨_, _, rfl, rfl, hzo⟩)⟩
      · refine ⟨_, Or.inr (hr.2 ⟨z, a, rfl, rfl, ?_⟩)⟩
        rcases (IsWellOrder.toIsTrichotomous (r := rn B (n0 + 1))).trichotomous z a with h | h | h
        · exact h
        · exact absurd h.symm ha
        · exfalso; have h : ev B a.1.1 < ev B z.1.1 := h; rw [hz] at h; exact absurd h (Ordinal.not_lt_zero _)
  let iso : rn B (n0 + 1) ≃r relF lo := ⟨Equiv.ofBijective (fun a => ⟨c a, hf.2 ⟨a, rfl⟩⟩)
      ⟨fun a b h => c_inj (congrArg Subtype.val h), fun ⟨x, hx⟩ => by obtain ⟨a, rfl⟩ := hf.1 hx; exact ⟨a, rfl⟩⟩, by
    intro a b
    refine hr.trans ⟨?_, fun h => ⟨a, b, rfl, rfl, h⟩⟩
    rintro ⟨a', b', h1, h2, h3⟩
    obtain rfl : a = a' := c_inj h1
    obtain rfl : b = b' := c_inj h2
    exact h3⟩
  haveI hw : IsWellOrder (Fld lo) (relF lo) := iso.symm.toRelEmbedding.isWellOrder
  exact le_PTO_of A h1 lo hw (fun M E H a _ hS => h3 M E H a hS) (Ordinal.lift_type_eq.{0, 1, 1}.2 ⟨iso⟩ |>.trans (Ordinal.lift_id'.{1, 1} _))
/-- The countable terms have values without gaps, up to `ψ_Ω(ω_n(K+1))`. -/
theorem pOm_le_type (n : ℕ) : pOm B n ≤ Ordinal.type (rn B (n + 1)) := by
  haveI : IsWellOrder (pOm B n).toType (· < ·) := isWellOrder_lt
  have h : ∀ a : (pOm B n).toType, ∃ x : Xn B (n + 1), ev B x.1.1 = typein (· < ·) a := by
    intro a
    have h1 : typein (· < ·) a < pOm B n := typein_lt_self a
    obtain ⟨t, h2, h3, h4⟩ := nogap _ (val_pOm B n) (pOm_lt B n) _ h1
    exact ⟨⟨⟨t, h2, h3⟩, by rw [h4]; exact h1.trans (pOm_lt B n)⟩, h4⟩
  choose f hf using h
  have := RelEmbedding.ordinal_type_le (r := ((· < ·) : (pOm B n).toType → (pOm B n).toType → Prop)) (s := rn B (n + 1))
    ⟨⟨f, fun a b h => by have := hf a; rw [h, hf b] at this; exact (typein_injective _ this).symm⟩, fun {a b} => by
      show ev B (f a).1.1 < ev B (f b).1.1 ↔ a < b
      rw [hf, hf]; exact typein_lt_typein _⟩
  rwa [type_toType] at this
/-- **The lower bound**: `ψ_Ω(ε_{K+1}) ≤ |KP + Π_N-reflection|` for every `N ≥ 3`. -/
theorem lower_own (B : Big N) : limO B ≤ PTO N := by
  rw [limO_eq]; exact Ordinal.iSup_le fun n => (pOm_le_type n).trans (level n)
/-- **`|KP + Π_N-reflection| = ψ_Ω(ε_{K+1})`** for every `N ≥ 3`. -/
theorem exact_own (B : Big N) : PTO N = limO B := le_antisymm (PTO_le_limO B) (lower_own B)
end ROCF.Nt
end
