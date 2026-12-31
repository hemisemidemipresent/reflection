import ReflectionOCF.Corollaries
import ReflectionOCF.Properties.Values
import ReflectionOCF.Single.Upper.UpperBound
import ReflectionOCF.Single.FundamentalCorrect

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
#print axioms ROCF.Single.dec
#print axioms ROCF.Single.Lv.up
#print axioms ROCF.Single.C_lt
#print axioms ROCF.Single.C_closed
#print axioms ROCF.Single.C_lt_iff
#print axioms ROCF.Single.C_inj
#print axioms ROCF.Single.C_const
#print axioms ROCF.Single.C_low
#print axioms ROCF.Single.Lv_pow
#print axioms ROCF.Single.C_tower
#print axioms ROCF.Single.C_T
#print axioms ROCF.Single.C_sq
#print axioms ROCF.Single.C_Om
#print axioms ROCF.Single.PTO_bigC
#print axioms ROCF.Single.Large.of_measurable
#print axioms ROCF.Single.lim_closed
#print axioms ROCF.Single.lim_lt
#print axioms ROCF.Single.eps_lt_lim
#print axioms ROCF.Single.H_NF
#print axioms ROCF.Single.H_normal
#print axioms ROCF.Single.C_lt_same
#print axioms ROCF.Single.lim_le_of_embed
#print axioms ROCF.Single.close
#print axioms ROCF.Single.H_close
#print axioms ROCF.Single.Os_rul
#print axioms ROCF.Single.mon
#print axioms ROCF.Single.V_lim
#print axioms ROCF.Single.PTO_le_lim
#print axioms ROCF.Single.PTOω_le_lim
#print axioms ROCF.Sw.least
#print axioms ROCF.Single.Ct.climb
#print axioms ROCF.Single.Ct.fl_RC
#print axioms ROCF.Single.Ct.fms_ex
#print axioms ROCF.Single.Ct.nogap
#print axioms ROCF.Single.Ct.level
#print axioms ROCF.Single.lim_le_PTOω
#print axioms ROCF.Single.limit_claim
#print axioms ROCF.CT.lt
#print axioms ROCF.CT.legal
#print axioms ROCF.CT.lt_iff
#print axioms ROCF.CT.legal_C_iff
#print axioms ROCF.CT.val_inj
#print axioms ROCF.CT.exists_iff
#print axioms ROCF.CT.wo
#print axioms ROCF.CT.type_eq
#print axioms ROCF.CT.seq
#print axioms ROCF.CT.mk_legal
#print axioms ROCF.CT.mk_val
#print axioms ROCF.CT.crit_lt
