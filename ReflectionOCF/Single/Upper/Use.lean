import ReflectionOCF.Single.Upper.Raise

/-!
# Use of the reflecting sets

`use`: let `Q` reflect on the indices of `(1, ξ, b)`, where `ξ` is the last exponent of `η`. Then every `γ ∈ 𝒢(W^Q)` below `η` with a smaller last exponent, and with accessible stage, is in `W^Q`.
By `∈`-induction on `Q`: raise `b` above the stage of `γ`, reflect to `P ∈ Q` with the last exponent of `γ` as the target, and use the extension lemma in `P`.
-/
namespace ROCF.Sw
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

section
variable {M : Type} {E : M → M → Prop} {T : M} {R : Rl M} {n : ℕ} (H : ModelKPRef E 3) (D : DR E R) (F : Fc E T R n)
include H D F
/-- The last exponent of a first argument whose critical parts are in `W^B`. -/
theorem dl_cx {B : M → Prop} (h0 : NE E T R B) {v ξ a : M} (hK : KS E T R (IB E T R B) v) (h1 : R.dl v ξ) (h2 : R.st v a) :
    R.Ob ξ ∧ R.Bd n ξ ∧ ∀ c, R.Co ξ c → AQ E T R B a c := by
  obtain ⟨α, hα⟩ := F.dgE (F.stB h2).1
  obtain ⟨ξ', g1, g2, g3⟩ := F.dlE hα
  obtain rfl := F.dl1 h1 g1
  exact ⟨(F.ltT g2).2.2.1, F.BdD le_rfl (F.dgB hα).2.2 g2, fun c hc => co_cx H D F h0 hK hα h2 (g3 c hc)⟩
theorem use (hn : 1 ≤ n) : ∀ Q η ξ b, Good E T R Q → R.dl η ξ → R.Bd n ξ → Cb E T R Q ξ b → R.Tm b → CX E T R (fun x => E x Q) b → Ac E T R Q b → Ch E T R 1 Q ξ b →
    ∀ γ, R.Bl γ η → GG E T R (fun x => E x Q) γ → Vd E T R (IB E T R fun x => E x Q) γ → IB E T R (fun x => E x Q) γ := by
  haveI := H.nonempty
  refine ind_dq H (P := fun Q => ∀ η ξ b, Good E T R Q → R.dl η ξ → R.Bd n ξ → Cb E T R Q ξ b → R.Tm b → CX E T R (fun x => E x Q) b → Ac E T R Q b → Ch E T R 1 Q ξ b →
    ∀ γ, R.Bl γ η → GG E T R (fun x => E x Q) γ → Vd E T R (IB E T R fun x => E x Q) γ → IB E T R (fun x => E x Q) γ)
    (by dz [D.dGood, D.edl, D.eBd n, D.dCb, D.eTm, D.dCX, D.dAc, D.dCh 1, D.eBl, D.dGG, D.dVd, D.dIB]) fun Q ih η ξ b hQ hξ Bξ hco Tb hb hAb hch γ hB hGγ hVγ => ?_
  by_contra hγ
  have h0 := hQ.ne H D
  obtain ⟨vγ, vη, hlt, ξ', ξ1, d1, d2, hξξ⟩ := F.BlI hB
  obtain rfl := F.dl1 hξ d2
  have hG := ((gg_iff H D F h0).1 hGγ).2
  have hW : ∀ d, IB E T R (fun x => E x Q) d → R.lt d γ := fun d hd => by
    rcases F.tot (F.VO (ib_v H D F hd)) (F.VO vγ) with h | h | h
    exacts [h, absurd (h ▸ hd) hγ, absurd (ib_reg H D F hd (Or.inr h) vγ hG hVγ) hγ]
  obtain ⟨a, ha, hAa⟩ := (vd_ac H D F h0 hW).1 hVγ
  have Ta := (F.stB ha).2.1
  have hac := st_cx H D F h0 hG.1 ha
  obtain ⟨b', Tb', hbb, hab, hb', hAb'⟩ : ∃ b', R.Tm b' ∧ leR R b b' ∧ leR R a b' ∧ CX E T R (fun x => E x Q) b' ∧ Ac E T R Q b' := by
    rcases F.tot (F.tmO Ta) (F.tmO Tb) with h | rfl | h
    · exact ⟨b, Tb, Or.inl rfl, Or.inr h, hb, hAb⟩
    · exact ⟨a, Ta, Or.inl rfl, Or.inl rfl, hac, hAa⟩
    · exact ⟨a, Ta, Or.inr h, Or.inl rfl, hac, hAa⟩
  have Oξ := (F.ltT hξξ).2.2.2
  have Bξ' : R.Bd (n + 1 - 1) ξ := by simpa using Bξ
  have hch' : Ch E T R 1 Q ξ b' := raise H D F Tb Tb' hbb (ac_ti H D F hAb') (n - 1) 1 (by omega) le_rfl Q hQ (fun _ h => h) ξ Oξ Bξ' hco hch
  obtain ⟨k, hk⟩ := F.idE hn Oξ Tb' Bξ'
  have kT := (F.idT hn hk).1
  have kL := (F.idT hn hk).2.2.2.2
  obtain ⟨_, Bξ2, hco'⟩ := dl_cx H D F h0 hG.1 d1 ha
  obtain ⟨ν', ν'T, h2, h3, h4⟩ := F.rq hn hk hξξ (fun c hc => (hco' c hc).1.tr F hab) (F.ObT F.z0T) (F.tmO Tb')
  obtain ⟨P, p1, p2, p3, p4, p5⟩ := (rs_iff H D F kT).1 (hch' k kT (F.ciI hn hk fun h => F.z0l (h ▸ hξξ))) ν' ν'T h2 (fun c cT hc => by
      rcases (h4 c).1 hc with h | h | rfl
      exacts [absurd h F.c0, (hco' c h).2, hb']) (fun i' i'T hi' hl => by
      rcases (h3 i').1 hi' with h | h
      · exact (ci_ll F hn h kL hl).elim
      · exact absurd h.1 F.k0) γ (F.vT vγ) hGγ
  have sub : ∀ x, E x P → E x Q := hQ.2.1 P p1
  have hP0 := p2.ne H D
  have hW' : ∀ d, IB E T R (fun x => E x P) d → R.lt d γ := fun d hd => hW d (ib_mono sub hd)
  have hKP := ((gg_iff H D F hP0).1 p5).2.1
  have hbP : CX E T R (fun x => E x P) b' := p4 b' (F.ObT (F.tmO Tb')) ((h4 b').2 (Or.inr (Or.inr rfl)))
  obtain ⟨a', ha', hD⟩ := hQ.2.2.2 P p1
  have hVP : Vd E T R (IB E T R fun x => E x P) γ := (vd_ac H D F hP0 hW').2 ⟨a, ha, ti_ac H D F (ac_ti H D F hAa) (fun c => CX.mono sub) (st_cx H D F hP0 hKP ha)⟩
  refine hγ (hQ.2.2.1 P p1 a' ha' γ (F.vT vγ) ⟨hP0, p2.2.1, hD, p5, vdA_of H D F hD vγ hVP, fun γ' _ hB' hG' hV' => ?_⟩)
  exact ih P p1 γ ξ' b' p2 d1 Bξ2 (fun c hc => ⟨(hco' c hc).1.tr F hab, p4 c (F.ObT (F.tmO (F.coT hc).2)) ((h4 c).2 (Or.inr (Or.inl hc)))⟩) Tb' hbP
    (ti_ac H D F (ac_ti H D F hAb') (fun c => CX.mono sub) hbP) (fun i iT hi => p3 i iT ((h3 i).2 (Or.inl hi))) γ' hB' hG' (vd_of H D F hV')
end
end ROCF.Sw
