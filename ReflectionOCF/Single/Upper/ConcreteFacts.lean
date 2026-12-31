import ReflectionOCF.Single.Upper.Concrete

/-!
# The facts hold for the relations on terms
-/
noncomputable section
open Ordinal Set
namespace ROCF.Single.Ct
open Nt.Tt
open Nt (Tt)
open ROCF.Sw (leR Fl)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {T : Ordinal.{0}} {n : ℕ}

theorem om_V (hL : Large T) (hn : 1 ≤ n) : Vt T n (cons (cons oo oo) oo) := by
  have h1 : Lg T n (cons oo oo) := (su_lg hL (b := oo) trivial trivial 1).1
  have h2 : val T (cons oo oo) < twr T n := by
    have := h1.ltT hL trivial
    exact this.trans_le ((twr_one).symm.le.trans (twr_mono hL hn))
  exact ⟨⟨h1, trivial, trivial, h2, (lst_iff hL (b := oo) h1 trivial trivial).2 (Or.inl rfl)⟩, _, _, rfl, fun h => by cases h⟩

theorem fl_RC (hL : Large T) (hn : 1 ≤ n) : Fl (fun _ => True) (RC T n) n where
  ltT x y h := ⟨trivial, trivial, h.1, h.2.1⟩
  tr x y h z h' := ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩
  irr x y h e := by subst e; exact lt_irrefl _ h.2.2
  tot x hx y hy := by
    rcases lt_trichotomy (val T x) (val T y) with h | h | h
    exacts [Or.inl ⟨hx, hy, h⟩, Or.inr (Or.inl (val_inj hL hx hy h)), Or.inr (Or.inr ⟨hy, hx, h⟩)]
  ObT _ _ := trivial
  VO x h := h.1
  z0T := trivial
  z0l x y h e := by subst e; exact absurd h.2.2 (Ordinal.not_lt_zero _)
  KV t d h := by
    obtain ⟨h1, h2⟩ := k_iff.1 h
    have := nd_V h1.1 h2.1
    exact ⟨h1, this, ⟨this.1, h1.1, h2.2⟩, kn_sz h1 h2⟩
  crM θ c d0 h := by
    obtain ⟨m, h1, h2⟩ := nd_max (T := T) (θ := val T θ) (val T θ) c ⟨d0, h.1.2.2, h.2⟩
    exact ⟨m, ⟨⟨h.1.1, h.1.2.1, h1.1⟩, h1.2⟩, fun d hd => (le_iff hL (nd_V hd.1.2.1.1 hd.1.2.2).1 (nd_V h.1.2.1.1 h1.1).1).2 (h2 d hd.1.2.2 hd.2)⟩
  crV θ c d h := by
    have := nd_V h.1.2.1.1 h.1.2.2
    exact ⟨this, this.1, h.1.1.1, h.2⟩
  Bt1 t s h := ⟨h.1, h.2.1, h.2.1.1, h.1.1, h.2.2.1⟩
  BtT t s h u hu h1 h2 := ⟨hu, h.2.1, h1.2.2, fun u' hu' h3 h4 => h.2.2.2 u' hu' h3 (h4.trans ((le_iff hL hu.1 h.1.1).1 h2))⟩
  climb t ht η hη h := by
    rcases climb hL ht hη h.2.2 with ⟨a, b, a', b', e, e', h1⟩ | ⟨δ, h1, h2⟩ | ⟨τ, h1, h2, h3, h4, h5⟩
    · left
      refine ⟨ht, hη, h.2.2, lxT a, lxT a', ⟨ht, a, b, e, rfl⟩, ⟨hη, a', b', e', rfl⟩, ?_⟩
      have g := ht.1; have g' := hη.1
      rw [e] at g; rw [e'] at g'
      exact ⟨lxT_lg g.1, lxT_lg g'.1, by rw [lxT_val hL g.1, lxT_val hL g'.1]; exact h1⟩
    · exact Or.inr (Or.inl ⟨δ, k_iff.2 ⟨hη, h1⟩, (le_iff hL ht.1 (nd_V hη.1 h1.1).1).2 h2⟩)
    · exact Or.inr (Or.inr ⟨τ, ⟨hη, h1, h3, h4⟩, (le_iff hL ht.1 h1.1).2 h2, fun d hd => (h5 d (k_iff.1 hd).2).imp (fun h => k_iff.2 ⟨hη, h⟩) fun h => ⟨ht, h⟩⟩)
  ksI t d h := by
    obtain ⟨h1, h2⟩ := h
    cases h2 with
    | b h => exact Or.inl (k_iff.2 ⟨h1, h⟩)
    | s h h' => exact Or.inr ⟨_, k_iff.2 ⟨h1, h⟩, nd_V h1.1 h.1, h'⟩
  tri v s h a ha b hb := by
    rcases h.2.2.2 v h.1 h.2.2.1 le_rfl with ⟨δ, h1, h2⟩ | h1
    · exact Or.inr (Or.inr ⟨δ, k_iff.2 ⟨h.1, h1⟩, (le_iff hL h.2.1.1 (nd_V h.1.1 h1.1).1).2 h2⟩)
    · have la : Lg T n a := by obtain ⟨hv, α, β, rfl, _, h3, _⟩ := ha; exact (cf_lg hv.1.1 h3).1
      have lb : Lg T n b := by obtain ⟨hv, α, β, rfl, _, h3, _⟩ := hb; exact (cf_lg hv.1.1 h3).1
      rcases h1 a b ha.2 hb.2 with h2 | ⟨h2, as, bs, au, bu, e1, e2, h3⟩
      · exact Or.inl ⟨lb, la, h2⟩
      · refine Or.inr (Or.inl ⟨h2, as, au, ⟨h.2.1, bs, e1⟩, ⟨h.1, bu, e2⟩, ?_, ?_, h3⟩)
        · have := h.2.1.1; rw [e1] at this; exact this.1
        · have := h.1.1; rw [e2] at this; exact this.1
  stE v h := by obtain ⟨a, ha⟩ := st_ex hL h; exact ⟨a, h, ha⟩
  stB v a h := by
    obtain ⟨hv, α, β, rfl, h0, h1, h2⟩ := h
    refine ⟨hv, cf_tm hv.1.1 h1, fun r hr => ?_⟩
    have := rt_sz hr.2; have := cf_sz h1
    show r.sz < (cons α β).sz
    simp only [Nt.Tt.sz]; omega
  st1 v a h a' h' := st_uq hL h.1 h.2 h'.2
  coA v a h := by
    obtain ⟨hv, α, β, rfl, h0, h1, h2⟩ := h
    exact arg_co hL hv h0 h1
  dgE v h := by obtain ⟨h1, a, b, rfl, h0⟩ := h; exact ⟨a, ⟨h1, a, b, rfl, h0⟩, b, rfl⟩
  dg1 v α h α' h' := by obtain ⟨_, _, rfl⟩ := h; obtain ⟨_, _, e⟩ := h'; cases e; rfl
  dgB v α h := by obtain ⟨h1, _, rfl⟩ := h; exact ⟨h1, h1.1.1, h1.1.1, h1.1.2.2.2.1⟩
  coD v α h c hc a ha := by
    obtain ⟨hv, α, β, rfl, h0, h1, h2⟩ := ha
    obtain ⟨_, _, e⟩ := h; cases e
    exact ⟨(le_iff hL (cf_lg hv.1.1 hc.2).1 (cf_lg hv.1.1 h1).1).2 (h2 c hc.2), arg_co hL hv h0 hc.2⟩
  dlE v α h := by
    obtain ⟨hv, β, rfl⟩ := h
    have h0 : α ≠ oo := by obtain ⟨_, _, _, e, h0⟩ := hv; cases e; exact h0
    exact ⟨lxT α, ⟨hv, α, β, rfl, rfl⟩, ⟨lxT_lg hv.1.1, hv.1.1, lxT_lt hL hv.1.1 h0⟩, fun c hc => ⟨hv.1.1, lxT_cf hc.2⟩⟩
  dl1 v α h α' h' := by obtain ⟨_, _, _, rfl, rfl⟩ := h; obtain ⟨_, _, _, e, rfl⟩ := h'; cases e; rfl
  BlI s v h := ⟨h.1, h.2.1, ⟨h.1.1, h.2.1.1, h.2.2.1⟩, h.2.2.2⟩
  hsT θ c h := ⟨h.1.1, h.2.1⟩
  sbV θ c d h := nd_V h.1.2.1.1 h.1.2.2
  sbK θ c d h e he := sb_k hL h (k_iff.1 he).2
  sbH θ c d h e he hH := hH.2.2 d h e he
  sbR θ c d h e he r hr := by
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
    obtain ⟨hd, α, β, rfl, h0, h5, _⟩ := he
    have h6 : Nd T (val T θ) c r := nd_sub h3 h4 (Or.inl ((nd_cf hd.1.1).2 ⟨e, h5, rt_nd hr.2⟩))
    exact (lt_or_ge (val T r) (val T θ)).imp (fun h => ⟨⟨h1, h2, h6⟩, h⟩) fun h => ⟨⟨h1, h2, h6⟩, h⟩
  rtN θ c h r hr := (lt_or_ge (val T r) (val T θ)).imp (fun h' => ⟨⟨h.1, h.2.1, rt_nd hr.2⟩, h'⟩) fun h' => ⟨⟨h.1, h.2.1, rt_nd hr.2⟩, h'⟩
  tmO a h := h.1
  tmV a h := ⟨h.tm, h.1, by obtain ⟨_, a, b, rfl, h0⟩ := h; exact Or.inr ⟨h0, rfl⟩⟩
  tmD c a h h' := ⟨h.1, (h.1.isO_iff hL).2 (h.2.2.trans (h'.1.ltT hL h'.2))⟩
  tmC a h := by
    obtain ⟨h1, h2⟩ := h
    cases a with
    | oo => exact Or.inl rfl
    | cons z b =>
      by_cases h0 : z = oo
      · subst h0
        refine Or.inr (Or.inr ⟨b, ⟨h1.2.1, h1.2.2.1⟩, ?_, ⟨h1.2.1, h1, lt_arg hL h1⟩, fun r hr => ⟨h1, Or.inl ⟨rfl, hr.2⟩⟩, fun c hc => ?_⟩)
        · show b.sz < (cons oo b).sz; simp only [Nt.Tt.sz]; omega
        · refine (le_iff hL hc.1 h1.2.1).2 (Order.lt_succ_iff.1 ?_)
          rw [← val_succ hL]; exact hc.2.2
      · exact Or.inr (Or.inl ⟨h1, z, b, rfl, h0⟩)
    | _ => exact h2.elim
  rtV a r h := rt_V h.1 h.2
  coT ξ c h := ⟨h.1, cf_tm h.1 h.2⟩
  SnT y e z h := by
    obtain ⟨h1, h2, h3⟩ := sn_lg hL h.2 h.1
    exact ⟨h1, h2, h.1, ⟨h1, h.1, sn_lt hL h.2 h.1⟩, sn_sz h.2, fun d hd => ⟨h.1, sn_cf h.2 d (hd.imp (fun h => h.2) fun h => h.2)⟩⟩
  dec x h h0 := by obtain ⟨y, e, h1⟩ := sn_dec h h0; exact ⟨y, e, h, h1⟩
  mid y e z h x h1 h2 := by
    obtain ⟨x', e', h3, h4, h5⟩ := sn_mid hL h.2 h.1 h1.2.1 h1.2.2 h2.2.2
    exact ⟨x', e', ⟨h1.2.1, h3⟩, ⟨(sn_lg hL h3 h1.2.1).2.1, (sn_lg hL h.2 h.1).2.1, h4⟩, (le_iff hL h1.1 (sn_lg hL h3 h1.2.1).1).2 h5⟩
  moE y e z h := by obtain ⟨a, b, h1⟩ := sn_mo h.2; exact ⟨a, b, (sn_lg hL h.2 h.1).2.1, h1⟩
  moT a b e h := by
    obtain ⟨h1, _, _, _, _, h2, h3⟩ := mo_val hL h.1 h.2
    exact ⟨h1, ⟨h.1, h2⟩, fun c hc => ⟨h.1, h3 c hc.2⟩⟩
  moL a b e h a' b' e' h' hlt := by
    obtain ⟨h1, h2, _⟩ := mo_val hL h.1 h.2
    obtain ⟨k1, k2, _⟩ := mo_val hL h'.1 h'.2
    exact (mo_lt hL h.1 h.2 h'.1 h'.2 hlt.2.2).imp (fun h => ⟨k1, h1, h⟩) fun h => ⟨h.1, k2, h2, h.2⟩
  Bd0 x h := (h.1.eq_oo hL).2 (Ordinal.lt_one_iff_zero.1 h.2)
  BdM k hk y e z h hz a b e' h' he := by
    subst he
    obtain ⟨h1, h2, h3, h4, h5, _⟩ := mo_val hL h'.1 h'.2
    refine ⟨h1, (opow_lt_opow_iff_right hL.one).1 (lt_of_le_of_lt ?_ hz.2)⟩
    rw [sn_val h.2, h5]
    exact (le_mul_left _ (h2.pos hL h4)).trans (le_add_left _ _)
  BdD k hk x h y h' := ⟨h'.1, h'.2.2.trans h.2⟩
  BdU k hk x h := ⟨h.1, h.2.trans_le (twr_mono hL (Nat.le_succ k))⟩
  lxE ξ h := ⟨_, h, rfl⟩
  lx1 ξ η h η' h' := h.2.trans h'.2.symm
  lxT ξ η h := by
    obtain ⟨h, rfl⟩ := h
    exact ⟨lxT_lg h, fun h0 => lxT_sz h0 h, fun c hc => ⟨h, lxT_cf hc.2⟩⟩
  lxB k hk ξ η h h' := by obtain ⟨h, rfl⟩ := h; exact ⟨lxT_lg h, lx_bd hL h h'.2⟩
  dfi ζ ξ h := by
    obtain ⟨h1, h2, h3⟩ := h
    rcases dfi_tree hL h1 h2 h3 with h4 | h4 | ⟨σ, s1, s2, s3, s4⟩
    · refine Or.inl fun c hc => ?_
      obtain ⟨c', h5, h6⟩ := h4 c hc.2
      exact ⟨c', ⟨h2, h5⟩, (le_iff hL (cf_lg h1 hc.2).1 (cf_lg h2 h5).1).2 h6⟩
    · exact Or.inr (Or.inl ⟨_, _, ⟨h1, rfl⟩, ⟨h2, rfl⟩, lxT_lg h1, lxT_lg h2, by rw [lxT_val hL h1, lxT_val hL h2]; exact h4⟩)
    · refine Or.inr (Or.inr ⟨σ, ⟨h1, s1, s2⟩, ⟨s1, h2, s3⟩, fun c hc => ?_⟩)
      have lc := cf_tm s1 hc.2
      obtain ⟨⟨c1, h5, h6⟩, c', k, h7, rfl⟩ := s4 c hc.2
      have lc' : rTm T n c' := h7.elim (fun h => by subst h; exact ⟨trivial, trivial⟩) fun h => cf_tm h1 h
      refine ⟨⟨c1, ⟨h2, h5⟩, (le_iff hL lc.1 (cf_lg h2 h5).1).2 h6⟩, c', h7.imp id (fun h => ⟨h1, h⟩), fun θ hθ => ⟨hθ.1, lc, fun d hd a ha => ?_⟩, ?_⟩
      · have := hθ.2.2 d ⟨⟨hd.1.1, lc', su_nd.1 hd.1.2.2⟩, hd.2⟩ a ha
        exact ⟨this.1, lc.1, this.2.2.trans_le (su_ge hL lc'.1 lc'.2 k)⟩
      · rintro θ c'' d hd rfl
        exact ⟨⟨hd.1.1, lc', su_nd.1 hd.1.2.2⟩, hd.2⟩
  hsZ := ⟨_, om_V hL hn, ⟨trivial, trivial⟩, fun d hd => hd.1.2.2.elim⟩
  crZ θ c d h e := by subst e; exact h.1.2.2.elim
  idT j hj k ξ b h := ⟨trivial, h.2.2.1, h.2.1, h.2.2, ξ, b, h⟩
  idI j hj k ξ b h k' ξ' b' h' e := by subst e; exact (id_lv h h').2
  idU j hj k ξ b h k' ξ' b' h' e e' := by subst e; subst e'; exact h.1.trans h'.1.symm
  idE j hj ξ h1 b h2 h3 := ⟨_, ξ, b, ⟨rfl, h2, h3⟩, rfl, rfl⟩
  llL j hj j' hj' i hi k hk := by
    constructor
    · rintro ⟨a, _, b, h, h1, h2⟩; rw [lv_inj hi h1, lv_inj hk h2]; exact h
    · exact fun h => ⟨j', Nat.lt_succ_iff.1 (List.mem_range.1 hj'), j, h, hi, hk⟩
  lv1 i k h := by obtain ⟨j', h1, j, h2, h3, h4⟩ := h; exact ⟨j', by omega, h4⟩
  lv2 j hj k hk i h := by obtain ⟨j', h1, j1, h2, h3, h4⟩ := h; exact ⟨j1, by rw [lv_inj hk h4]; exact h2, h3⟩
  lv3 j hj j' hj' k h h' := lv_inj h h'
  lvK ν k h := by obtain ⟨_, j, h1, h2⟩ := h; exact ⟨j, by omega, h2⟩
  kyT _ _ _ := trivial
  cfT _ _ _ := trivial
  k0 ν i h e := by subst e; obtain ⟨⟨_, _, _, h, _⟩, _⟩ := h; cases h
  c0 ν c h e := by subst e; obtain ⟨_, _, _, h, _⟩ := h; cases h
  ciE j hj i ζ b h := by
    have hj := List.mem_range.1 hj
    have h : cF T n (n + 1 - j) j i ζ b := h
    rw [show n + 1 - j = (n - j) + 1 by omega] at h
    refine ⟨h.1, h.2.imp id fun ⟨h1, η, h2, h3⟩ => ⟨h1, η, h2, ?_⟩⟩
    show cF T n (n + 1 - (j + 1)) _ _ _ _
    rwa [show n + 1 - (j + 1) = n - j by omega]
  ciI j hj i ζ b h h0 := by
    have hj := List.mem_range.1 hj
    show cF T n (n + 1 - j) j i ζ b
    rw [show n + 1 - j = (n - j) + 1 by omega]
    exact ⟨h0, Or.inl h⟩
  ciS j hj ζ η h h0 i ζ' b h' e := by
    subst e
    have hj := List.mem_range.1 hj
    have h' : cF T n (n + 1 - (j + 1)) (j + 1) i ζ' b := h'
    rw [show n + 1 - (j + 1) = n - j by omega] at h'
    show cF T n (n + 1 - j) j i ζ b
    rw [show n + 1 - j = (n - j) + 1 by omega]
    exact ⟨h0, Or.inr ⟨hj, ζ', h, h'⟩⟩
  ciT j hj i ζ b h := by
    have hj := List.mem_range.1 hj
    have key : ∀ m j ζ, m + j = n + 1 → cF T n m j i ζ b → ∃ j', j' < n + 1 ∧ j ≤ j' ∧ ∃ ξ', rId T n j' i ξ' b ∧ leR (RC T n) ξ' ζ ∧ ∀ c, rCo T n ξ' c → rCo T n ζ c := by
      intro m
      induction m with
      | zero => exact fun _ _ _ h => h.elim
      | succ m ih =>
        rintro j ζ e ⟨h0, h | ⟨h1, η, ⟨h2, rfl⟩, h3⟩⟩
        · exact ⟨j, by omega, le_rfl, ζ, h, Or.inl rfl, fun c h => h⟩
        · obtain ⟨j', k1, k2, ξ', k3, k4, k5⟩ := ih (j + 1) (lxT ζ) (by omega) h3
          refine ⟨j', k1, by omega, ξ', k3, ?_, fun c hc => ⟨h2, lxT_cf (k5 c hc).2⟩⟩
          exact (le_iff hL k3.2.2.1 h2).2 (((le_iff hL k3.2.2.1 (lxT_lg h2)).1 k4).trans (lxT_le hL h2))
    obtain ⟨j', h1, h2, ξ', h3, h4, h5⟩ := key _ j ζ (by omega) h
    exact ⟨j', h1, h2, i, ξ', b, h3, rfl, rfl, h4, h5⟩
  lwD j hj k ξ b h ν h' := by
    obtain ⟨j', _, ξ', b', ζ, h1, h2, h3, h4, h5⟩ := h'
    obtain ⟨rfl, rfl, rfl⟩ := id_lv h h1
    exact ⟨ζ, h2, h3, h4, h5⟩
  tg1 ν ζ h ζ' h' := tg_inj h h'
  lwM j hj k ξ b h ν h' k' ξ' b' hk e ζ hζ hlt := by
    subst e
    obtain ⟨j', hj', ξ1, b1, ζ', h1, h2, h3, h4, h5⟩ := h'
    obtain ⟨rfl, rfl, rfl⟩ := id_lv h h1
    obtain rfl := tg_inj hζ h2
    refine ⟨j, hj', ξ', b', ζ, hk, h2, hlt, h4, fun i hi => (h5 i hi).imp_left ?_⟩
    rintro ⟨a, a1, a2, a3, a4, a5⟩
    exact ⟨a, a1, a2, a3, a4, by rw [← lv_inj ⟨ξ, b', h⟩ a5]; exact ⟨ξ', b', hk⟩⟩
  rq j hj k ξ b h ζ hζ hc ν _ c0 _ := by
    have hj := List.mem_range.1 hj
    have f1 : {i | rCi T n j i ζ b ∨ (rKy T n ν i ∧ rll T n i k)}.Finite := by
      refine (ci_fin b (n + 1 - j) j ζ).union ?_
      cases ν with
      | ps ζ' F e => exact (mem_fin F).subset fun i hi => by obtain ⟨⟨⟨_, _, _, e, h⟩, _⟩, _⟩ := hi; cases e; exact h
      | _ => exact finite_empty.subset fun i hi => by obtain ⟨⟨⟨_, _, _, e, h⟩, _⟩, _⟩ := hi; cases e
    have f2 : {c | rCf ν c ∨ rCo T n ζ c ∨ c = c0}.Finite := by
      refine Finite.union ?_ (((cf_fin ζ).subset fun c h => h.2).union (finite_singleton c0))
      cases ν with
      | ps ζ' F e => exact (mem_fin e).subset fun i hi => by obtain ⟨_, _, _, e, h⟩ := hi; cases e; exact h
      | _ => exact finite_empty.subset fun i hi => by obtain ⟨_, _, _, e, h⟩ := hi; cases e
    obtain ⟨F, hF⟩ := list_ex f1
    obtain ⟨e, he⟩ := list_ex f2
    have cI : ∀ {i}, rCi T n j i ζ b → rKy T n (ps ζ F e) i := fun {i} hi => by
      obtain ⟨j', h1, _, ξ', h2, _⟩ := ci_ex hL h.2.1 _ j ζ i (by omega) hζ.1 hi
      exact ⟨⟨_, _, _, rfl, (hF i).2 (Or.inl hi)⟩, j', by omega, _, _, h2⟩
    have mF : ∀ {i}, rKy T n (ps ζ F e) i → rCi T n j i ζ b ∨ (rKy T n ν i ∧ rll T n i k) := fun {i} hi => by
      obtain ⟨⟨_, _, _, e, h⟩, _⟩ := hi; cases e; exact (hF i).1 h
    have mC : ∀ {c}, rCf (ps ζ F e) c ↔ rCf ν c ∨ rCo T n ζ c ∨ c = c0 := fun {c} =>
      ⟨fun hi => by obtain ⟨_, _, _, e, h⟩ := hi; cases e; exact (he c).1 h, fun h => ⟨_, _, _, rfl, (he c).2 h⟩⟩
    refine ⟨ps ζ F e, trivial, ⟨j, by omega, ξ, b, ζ, h, ⟨_, _, rfl⟩, hζ, fun c h => ⟨hc c h, mC.2 (Or.inr (Or.inl h))⟩, fun i hi => (mF hi).symm.imp_left fun h => h.2⟩, fun i hi => mF hi, ?_, ?_,
      fun c h => mC.1 h, fun c h => mC.2 (Or.inl h), fun c h => mC.2 (Or.inr (Or.inl h)), mC.2 (Or.inr (Or.inr rfl))⟩
    · rintro i ζ' b' h1 rfl rfl; exact cI h1
    · exact fun i h1 h2 => ⟨⟨_, _, _, rfl, (hF i).2 (Or.inr ⟨h1, h2⟩)⟩, h1.2⟩
end ROCF.Single.Ct
