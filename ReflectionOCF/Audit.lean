import ReflectionOCF.Corollaries
import ReflectionOCF.Properties.Values

/-!
# Axiom audit

Every line should list only `propext`, `Classical.choice`, `Quot.sound`. This file is not imported by the library; run
`lake env lean ReflectionOCF/Audit.lean`.
-/

/-- The main theorem, restated. -/
example {N : ℕ} (B : ROCF.Own.Big N) : ROCF.PTO N = ROCF.Own.limO B := ROCF.Nt.exact_own B

#print axioms ROCF.KPc.hf
#print axioms ROCF.KPc.ranking
#print axioms ROCF.Own.Pos.inter
#print axioms ROCF.Own.Dg.val_lt
#print axioms ROCF.Own.psi_inj
#print axioms ROCF.Own.Mh.refl
#print axioms ROCF.Own.Mh.sn
#print axioms ROCF.Own.psi_lt
#print axioms ROCF.Own.pc_add
#print axioms ROCF.Own.H_crd
#print axioms ROCF.Own.H_interp
#print axioms ROCF.Own.psi_inv
#print axioms ROCF.Own.sys
#print axioms ROCF.ON.link3
#print axioms ROCF.ON.ax_rfN
#print axioms ROCF.ON.read_off
#print axioms ROCF.exists_modelN
#print axioms ROCF.KPc.modelN
#print axioms ROCF.Own.limO_eq
#print axioms ROCF.Own.limO_lt
#print axioms ROCF.upper_boundN
#print axioms ROCF.PTO_le_limO
#print axioms ROCF.PTO_le_own
#print axioms ROCF.Own.NU.posn
#print axioms ROCF.Ind.posS
#print axioms ROCF.Indescribable.pos
#print axioms ROCF.Own.PTO_le_measurable
#print axioms ROCF.Own.Loc.val
#print axioms ROCF.Own.h_powK
#print axioms ROCF.Own.h_powA
#print axioms ROCF.Own.H_cd
#print axioms ROCF.Own.H_exp
#print axioms ROCF.Own.cm_hull
#print axioms ROCF.Own.ph_ph
#print axioms ROCF.Own.psi_zero
#print axioms ROCF.Own.psi_1
#print axioms ROCF.Own.psi_Om
#print axioms ROCF.Own.code_inj
#print axioms ROCF.Own.adm_nil
#print axioms ROCF.Ln.wr_step
#print axioms ROCF.Ln.g_sub
#print axioms ROCF.Ln.main
#print axioms ROCF.Ln.least
#print axioms ROCF.Ln.tab_ex
#print axioms ROCF.Ln.Fl.im
#print axioms ROCF.Ln.un_fl
#print axioms ROCF.Ln.least_F
#print axioms ROCF.Nt.ev_inj
#print axioms ROCF.Nt.den_hull
#print axioms ROCF.Nt.nogap
#print axioms ROCF.Nt.val_pOm
#print axioms ROCF.Nt.fg
#print axioms ROCF.Nt.rec3
#print axioms ROCF.Nt.ind3
#print axioms ROCF.Nt.cmp_ok
#print axioms ROCF.Nt.adm_pos
#print axioms ROCF.Nt.dc_Lg
#print axioms ROCF.Nt.fms_ex
#print axioms ROCF.Nt.level
#print axioms ROCF.Nt.lower_own
#print axioms ROCF.Nt.exact_own
#print axioms ROCF.Nt.limO_indep
#print axioms ROCF.Nt.exact_type
#print axioms ROCF.Nt.exact_indescribable
#print axioms ROCF.Nt.exact_measurable
#print axioms ROCF.Nt.exact_omega
