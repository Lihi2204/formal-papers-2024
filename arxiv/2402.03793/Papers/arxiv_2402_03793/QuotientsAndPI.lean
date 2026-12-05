module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanu Bera, Sugata Mandal, Soumendu Nandy,
   "Quantum Heisenberg Enveloping Algebra", arXiv:2402.03793, https://arxiv.org/abs/2402.03793.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.PolynomialIdentity.MinimalDegree
public import PaperLib.Algebra.PolynomialIdentity.Posner
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Papers.arxiv_2402_03793.Defs
public import Papers.arxiv_2402_03793.QuantumPlaneMod
public import Papers.arxiv_2402_03793.QuantumPlanePI
public import TauCeti.QuantumGroups.QuantumPlane.Basic

import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# PI Characterization, Posner Specialization, and Torsion Quotients of $\mathcal{H}_{p,q}$

This module formalizes Subsection 2.3 and Subsections 6.1–6.2 of Bera, Mandal, and Nandy
(*Quantum Heisenberg Enveloping Algebras at roots of unity*, `arXiv:2402.03793v1`) in Lean with
standard axioms:
- Subsection 2.3 (`qh_isPI_iff`, Proposition 2.2 / Gaddis `[jg]` Proposition 3.11): under
  $p, q \ne 0$ and $p q \ne 1$, $\mathcal{H}_{p,q}$ is a PI algebra iff $p$ and $q$ are roots of
  unity.
- Theorem 2.1 (`\label{pos}`, `qh_posner_theorem`) and Proposition 2.3 (`\label{main}`,
  `qh_isSimpleModule_finrank_le_piDegree`, `qh_exists_isSimpleModule_finrank_eq_piDegree`): Posner
  structure and the simple-module dimension bound/attainment
  $\dim_k V \le \mathrm{PI\text{-}deg}(\mathcal{H}_{p,q})$.
- Subsections 6.1–6.2 (`qhQuotientZAlgEquiv`, `qhQuotientThetaAlgEquiv`): quotient isomorphisms
  $\mathcal{H}_{p,q}/\langle z\rangle \simeq_k \mathcal{O}_q(k^2)$ and
  $\mathcal{H}_{p,q}/\langle \theta\rangle \simeq_k \mathcal{O}_p(k^2)$, quotient PI degrees,
  dimension classifications for $z$- and $\theta$-torsion simple modules, and explicit
  realizations of maximal $z$-torsion and $\theta$-torsion simple modules of dimensions $n$ and
  $m$.
-/

public noncomputable section

namespace Papers.arxiv_2402_03793

/-! ### 1. Subsection 2.3: PI characterization, Posner's theorem, and simple-module bounds -/

section PIAlgebra

private lemma qh_finite_center_subring {k : Type*} [Field k] {p q : k} {l : ℕ}
    (hp₀ : p ≠ 0) (hq₀ : q ≠ 0) (hpq : p * q ≠ 1) (hl₀ : 0 < l)
    (hlp : p ^ l = 1) (hlq : q ^ l = 1) :
    let C : Subring (QuantumHeisenberg k p q) :=
      Subring.closure (Set.range (algebraMap k (QuantumHeisenberg k p q)) ∪
        {qhZ k p q ^ l, qhX k p q ^ l, qhY k p q ^ l})
    C ≤ Subring.center (QuantumHeisenberg k p q) ∧ Module.Finite C (QuantumHeisenberg k p q) := by
  classical
  dsimp only
  let zl := qhZ k p q ^ l
  let xl := qhX k p q ^ l
  let yl := qhY k p q ^ l
  let C : Subring (QuantumHeisenberg k p q) :=
    Subring.closure (Set.range (algebraMap k (QuantumHeisenberg k p q)) ∪ {zl, xl, yl})
  have hz_c : zl ∈ Subalgebra.center k (QuantumHeisenberg k p q) := qhZ_pow_mem_center hp₀ hlp
  have hx_c : xl ∈ Subalgebra.center k (QuantumHeisenberg k p q) :=
    qhX_pow_mem_center hp₀ hpq hlp hlq
  have hy_c : yl ∈ Subalgebra.center k (QuantumHeisenberg k p q) :=
    qhY_pow_mem_center hp₀ hpq hlp hlq
  have hC_cent : C ≤ Subring.center (QuantumHeisenberg k p q) := by
    rw [Subring.closure_le]
    rintro u (⟨a, rfl⟩ | rfl | rfl | rfl)
    · exact Subring.mem_center_iff.mpr fun _ ↦ (Algebra.commutes a _).symm
    · exact hz_c
    · exact hx_c
    · exact hy_c
  let s : Finset (QuantumHeisenberg k p q) :=
    Finset.image (fun ijk : Fin l × Fin l × Fin l ↦
      qhPBWBasis hp₀ hq₀ (ijk.1.1, ijk.2.1.1, ijk.2.2.1)) Finset.univ
  have hfin : Module.Finite C (QuantumHeisenberg k p q) := by
    refine ⟨⟨s, eq_top_iff.mpr fun w _ ↦ ?_⟩⟩
    rw [← (qhPBWBasis hp₀ hq₀).linearCombination_repr w, Finsupp.linearCombination_apply,
      Finsupp.sum]
    refine Submodule.sum_mem _ fun ⟨i, j, r⟩ _ ↦ ?_
    let coeffC : C :=
      ⟨algebraMap k _ ((qhPBWBasis hp₀ hq₀).repr w (i, j, r)) *
          zl ^ (i / l) * xl ^ (j / l) * yl ^ (r / l),
        C.mul_mem (C.mul_mem (C.mul_mem (Subring.subset_closure (Or.inl ⟨_, rfl⟩))
          (C.pow_mem (Subring.subset_closure (Or.inr (Or.inl rfl))) _))
          (C.pow_mem (Subring.subset_closure (Or.inr (Or.inr (Or.inl rfl)))) _))
          (C.pow_mem (Subring.subset_closure (Or.inr (Or.inr (Or.inr rfl)))) _)⟩
    have h_alg : ((qhPBWBasis hp₀ hq₀).repr w (i, j, r)) • qhPBWBasis hp₀ hq₀ (i, j, r) =
        coeffC • qhPBWBasis hp₀ hq₀ (i % l, j % l, r % l) := by
      change _ = algebraMap k _ _ * zl ^ (i / l) * xl ^ (j / l) * yl ^ (r / l) *
        qhPBWBasis hp₀ hq₀ (i % l, j % l, r % l)
      rw [Algebra.smul_def, qhPBWBasis_apply, qhPBWBasis_apply]
      have hxcomm : xl ^ (j / l) * qhZ k p q ^ (i % l) =
          qhZ k p q ^ (i % l) * xl ^ (j / l) :=
        (Subalgebra.mem_center_iff.mp (Subalgebra.pow_mem _ hx_c (j / l)) _).symm
      have hycomm₁ : yl ^ (r / l) * qhZ k p q ^ (i % l) =
          qhZ k p q ^ (i % l) * yl ^ (r / l) :=
        (Subalgebra.mem_center_iff.mp (Subalgebra.pow_mem _ hy_c (r / l)) _).symm
      have hycomm₂ : yl ^ (r / l) * qhX k p q ^ (j % l) =
          qhX k p q ^ (j % l) * yl ^ (r / l) :=
        (Subalgebra.mem_center_iff.mp (Subalgebra.pow_mem _ hy_c (r / l)) _).symm
      calc algebraMap k _ ((qhPBWBasis hp₀ hq₀).repr w (i, j, r)) *
            (qhZ k p q ^ i * qhX k p q ^ j * qhY k p q ^ r)
          = algebraMap k _ ((qhPBWBasis hp₀ hq₀).repr w (i, j, r)) *
              (((zl ^ (i / l) * qhZ k p q ^ (i % l)) *
                (xl ^ (j / l) * qhX k p q ^ (j % l))) *
                (yl ^ (r / l) * qhY k p q ^ (r % l))) := by
            rw [← pow_mul, ← pow_add, Nat.div_add_mod, ← pow_mul, ← pow_add, Nat.div_add_mod,
              ← pow_mul, ← pow_add, Nat.div_add_mod]
        _ = algebraMap k _ ((qhPBWBasis hp₀ hq₀).repr w (i, j, r)) *
              zl ^ (i / l) * xl ^ (j / l) * yl ^ (r / l) *
              (qhZ k p q ^ (i % l) * qhX k p q ^ (j % l) * qhY k p q ^ (r % l)) := by
            have hxL : qhZ k p q ^ (i % l) * (xl ^ (j / l) * (qhX k p q ^ (j % l) *
                (yl ^ (r / l) * qhY k p q ^ (r % l)))) =
                xl ^ (j / l) * yl ^ (r / l) *
                (qhZ k p q ^ (i % l) * qhX k p q ^ (j % l) * qhY k p q ^ (r % l)) := by
              rw [← mul_assoc (qhZ k p q ^ (i % l)), ← hxcomm, mul_assoc (xl ^ (j / l)),
                ← mul_assoc (qhX k p q ^ (j % l)), ← hycomm₂, mul_assoc (yl ^ (r / l)),
                ← mul_assoc (qhZ k p q ^ (i % l)), ← hycomm₁]
              simp only [mul_assoc]
            simp only [mul_assoc] at *; rw [hxL]
    rw [h_alg]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨(⟨i % l, Nat.mod_lt _ hl₀⟩, ⟨j % l, Nat.mod_lt _ hl₀⟩, ⟨r % l, Nat.mod_lt _ hl₀⟩),
          Finset.mem_univ _, rfl⟩)))
  exact ⟨hC_cent, hfin⟩

private def qhOfQuantumPlaneLeft {k : Type*} [Field k] {p q : k} (hp₀ : p ≠ 0) :
    TauCeti.QuantumPlane p →ₐ[k] QuantumHeisenberg k p q :=
  TauCeti.QuantumPlane.lift (qhX k p q) (qhZ k p q) (qhX_mul_qhZ hp₀)

private lemma qhOfQuantumPlaneLeft_injective {k : Type*} [Field k] {p q : k}
    (hp₀ : p ≠ 0) (hq₀ : q ≠ 0) :
    Function.Injective (qhOfQuantumPlaneLeft (k := k) (p := p) (q := q) hp₀) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have hsum : qhOfQuantumPlaneLeft (q := q) hp₀ w =
      ∑ ab ∈ ((TauCeti.QuantumPlane.basis p).repr w).support,
        ((TauCeti.QuantumPlane.basis p).repr w ab) • qhPBWBasis hp₀ hq₀ (ab.1, ab.2, 0) := by
    conv_lhs =>
      rw [← (TauCeti.QuantumPlane.basis p).linearCombination_repr w,
        Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [map_smul, TauCeti.QuantumPlane.basis_apply, map_mul, map_pow, map_pow,
      qhOfQuantumPlaneLeft, TauCeti.QuantumPlane.lift_y, TauCeti.QuantumPlane.lift_x,
      qhPBWBasis_apply, pow_zero, mul_one]
  rw [hw] at hsum
  apply (TauCeti.QuantumPlane.basis p).repr.injective
  ext ⟨i, j⟩
  rw [map_zero, Finsupp.zero_apply]
  have hcoord := congrArg ((qhPBWBasis hp₀ hq₀).coord (i, j, 0)) hsum.symm
  rw [map_zero, map_sum] at hcoord
  have hterm : ∀ ab ∈ ((TauCeti.QuantumPlane.basis p).repr w).support,
      (qhPBWBasis hp₀ hq₀).coord (i, j, 0)
        (((TauCeti.QuantumPlane.basis p).repr w ab) • qhPBWBasis hp₀ hq₀ (ab.1, ab.2, 0)) =
        if ab = (i, j) then (TauCeti.QuantumPlane.basis p).repr w (i, j) else 0 := fun ⟨a, b⟩ _ ↦ by
    rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      smul_eq_mul]
    by_cases h : (a, b) = (i, j)
    · obtain ⟨rfl, rfl⟩ := h; simp
    · have hne : (a, b, 0) ≠ (i, j, 0) := fun heq ↦ h (by simpa using heq)
      simp [h, hne]
  by_cases hmem : (i, j) ∈ ((TauCeti.QuantumPlane.basis p).repr w).support
  · rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single (i, j)
      (fun ab _ hab ↦ by simp [hab]) (fun h ↦ absurd hmem h)] at hcoord
    simpa using hcoord
  · exact Finsupp.notMem_support_iff.mp hmem

private def qhToQuantumPlaneRight (k : Type*) [Field k] (p q : k) :
    QuantumHeisenberg k p q →ₐ[k] TauCeti.QuantumPlane q :=
  qhLiftAlgHom (TauCeti.QuantumPlane.y q) (TauCeti.QuantumPlane.x q) 0
    (by simp) (by simp) (by rw [TauCeti.QuantumPlane.x_mul_y, sub_self])

private lemma qhToQuantumPlaneRight_map_qhX (k : Type*) [Field k] (p q : k) :
    qhToQuantumPlaneRight k p q (qhX k p q) = TauCeti.QuantumPlane.y q :=
  qhLiftAlgHom_qhX ..

private lemma qhToQuantumPlaneRight_map_qhY (k : Type*) [Field k] (p q : k) :
    qhToQuantumPlaneRight k p q (qhY k p q) = TauCeti.QuantumPlane.x q :=
  qhLiftAlgHom_qhY ..

private lemma qhToQuantumPlaneRight_map_qhZ (k : Type*) [Field k] (p q : k) :
    qhToQuantumPlaneRight k p q (qhZ k p q) = 0 :=
  qhLiftAlgHom_qhZ ..

private lemma qhToQuantumPlaneRight_surjective (k : Type*) [Field k] (p q : k) :
    Function.Surjective (qhToQuantumPlaneRight k p q) := fun w ↦ by
  have hw : w ∈ Algebra.adjoin k ({TauCeti.QuantumPlane.x q, TauCeti.QuantumPlane.y q} :
      Set (TauCeti.QuantumPlane q)) := by
    rw [quantumPlane_adjoin_eq_top]; trivial
  have hmem : w ∈ (qhToQuantumPlaneRight k p q).range := by
    refine (Algebra.adjoin_le_iff.mpr ?_) hw
    rintro u (rfl | rfl)
    · exact ⟨qhY k p q, qhToQuantumPlaneRight_map_qhY k p q⟩
    · exact ⟨qhX k p q, qhToQuantumPlaneRight_map_qhX k p q⟩
  exact hmem

/-- Necessity of root-of-unity parameters for `QuantumHeisenberg k p q` to be PI (holding even
without $p q \ne 1$). -/
theorem qh_isOfFinOrder_of_isPI {k : Type*} [Field k] {p q : k} (hp₀ : p ≠ 0) (hq₀ : q ≠ 0)
    (hPI : Algebra.IsPI k (QuantumHeisenberg k p q)) :
    IsOfFinOrder p ∧ IsOfFinOrder q := by
  have hPI_p : Algebra.IsPI k (TauCeti.QuantumPlane p) :=
    hPI.of_injective (qhOfQuantumPlaneLeft (q := q) hp₀) (qhOfQuantumPlaneLeft_injective hp₀ hq₀)
  have hPI_q : Algebra.IsPI k (TauCeti.QuantumPlane q) :=
    hPI.of_surjective (qhToQuantumPlaneRight k p q) (qhToQuantumPlaneRight_surjective k p q)
  exact ⟨(quantumPlane_isPI_iff hp₀).mp hPI_p, (quantumPlane_isPI_iff hq₀).mp hPI_q⟩

/-- **Proposition 2.2** (`[jg]`, Proposition 3.11): under $p, q \ne 0$ and $p q \ne 1$,
$\mathcal{H}_{p,q}$ is a PI algebra if and only if $p$ and $q$ are roots of unity. -/
theorem qh_isPI_iff {k : Type*} [Field k] {p q : k} (hp₀ : p ≠ 0) (hq₀ : q ≠ 0)
    (hpq : p * q ≠ 1) :
    Algebra.IsPI k (QuantumHeisenberg k p q) ↔ IsOfFinOrder p ∧ IsOfFinOrder q := by
  refine ⟨qh_isOfFinOrder_of_isPI hp₀ hq₀, fun ⟨hpfin, hqfin⟩ ↦ ?_⟩
  obtain ⟨m, hm₀, hpm⟩ := isOfFinOrder_iff_pow_eq_one.mp hpfin
  obtain ⟨n, hn₀, hqn⟩ := isOfFinOrder_iff_pow_eq_one.mp hqfin
  let l := m * n
  have hl₀ : 0 < l := Nat.mul_pos hm₀ hn₀
  have hpl : p ^ l = 1 := by rw [show l = m * n from rfl, pow_mul, hpm, one_pow]
  have hql : q ^ l = 1 := by rw [show l = n * m from mul_comm m n, pow_mul, hqn, one_pow]
  obtain ⟨hC_cent, hfin⟩ := qh_finite_center_subring hp₀ hq₀ hpq hl₀ hpl hql
  exact Algebra.isPI_of_finite_subring_le_center k _ hC_cent

/-- **Theorem 2.1** (`\label{pos}`, Posner's theorem specialized to $\mathcal{H}_{p,q}$): for
roots of unity $p, q \in k^*$ with $p q \ne 1$, the Posner quotient $Q = Q(\mathcal{H}_{p,q})$
is a finite-dimensional central simple algebra over $Z(Q)$, with $Z(Q)$ canonically isomorphic
to $\mathrm{Frac}(Z(\mathcal{H}_{p,q}))$, and
$\dim_{Z(Q)} Q = \mathrm{PI\text{-}deg}(\mathcal{H}_{p,q})^2$. -/
theorem qh_posner_theorem {k : Type*} [Field k] {p q : k} (hp₀ : p ≠ 0) (hq₀ : q ≠ 0)
    (hpq : p * q ≠ 1) (hpfin : IsOfFinOrder p) (hqfin : IsOfFinOrder q) :
    let _ : IsPrimeRing (QuantumHeisenberg k p q) := qh_isPrimeRing hp₀ hq₀
    let Q := IsPrimeRing.PosnerQuotient (QuantumHeisenberg k p q)
    let ZQ := Subring.center Q
    let _ : Algebra.IsPI k (QuantumHeisenberg k p q) :=
      (qh_isPI_iff hp₀ hq₀ hpq).mpr ⟨hpfin, hqfin⟩
    let _ : Algebra.IsPI ℤ (QuantumHeisenberg k p q) :=
      (IsPrimeRing.isPI_int_iff_isPI_field k).mpr inferInstance
    let _ : Field ZQ := IsPrimeRing.isField_center_posnerQuotient.toField
    IsSimpleRing Q ∧ Algebra.IsCentral ZQ Q ∧ FiniteDimensional ZQ Q ∧
      (∃ e : ZQ ≃+* FractionRing (Subring.center (QuantumHeisenberg k p q)),
        ∀ z : Subring.center (QuantumHeisenberg k p q),
          e.symm (algebraMap (Subring.center (QuantumHeisenberg k p q))
            (FractionRing (Subring.center (QuantumHeisenberg k p q))) z) =
              ⟨OreLocalization.numeratorRingHom z.1,
                OreLocalization.numeratorRingHom_mem_center z.2⟩) ∧
      1 ≤ Algebra.piDegree (QuantumHeisenberg k p q) ∧
      Algebra.minPIDegree (QuantumHeisenberg k p q) =
        2 * Algebra.piDegree (QuantumHeisenberg k p q) ∧
      TauCeti.Algebra.deg ZQ Q = Algebra.piDegree (QuantumHeisenberg k p q) ∧
      Module.finrank ZQ Q = Algebra.piDegree (QuantumHeisenberg k p q) ^ 2 := by
  let _ : IsPrimeRing (QuantumHeisenberg k p q) := qh_isPrimeRing hp₀ hq₀
  have _ : Algebra.IsPI k (QuantumHeisenberg k p q) :=
    (qh_isPI_iff hp₀ hq₀ hpq).mpr ⟨hpfin, hqfin⟩
  have _ : Algebra.IsPI ℤ (QuantumHeisenberg k p q) :=
    (IsPrimeRing.isPI_int_iff_isPI_field k).mpr inferInstance
  exact ⟨IsPrimeRing.isSimpleRing_posnerQuotient,
    (IsPrimeRing.posner_theorem (A := QuantumHeisenberg k p q)).1,
    (IsPrimeRing.posner_theorem (A := QuantumHeisenberg k p q)).2.1,
    ⟨IsPrimeRing.centerPosnerQuotientRingEquivFractionRing (QuantumHeisenberg k p q),
      fun z ↦ IsPrimeRing.centerPosnerQuotientRingEquivFractionRing_symm_algebraMap z⟩,
    (IsPrimeRing.posner_theorem (A := QuantumHeisenberg k p q)).2.2⟩

/-- **Proposition 2.3** (`\label{main}`, dimension bound part): over an algebraically closed field
$k$, any simple right $\mathcal{H}_{p,q}$-module $V$ (for roots of unity $p, q$ with $p q \ne 1$)
is finite-dimensional with $1 \le \dim_k V \le \mathrm{PI\text{-}deg}(\mathcal{H}_{p,q})$ and
$\mathcal{H}_{p,q}^{\mathrm{op}}/\mathrm{ann}(V) \simeq_k M_{\dim V}(k)$. -/
theorem qh_isSimpleModule_finrank_le_piDegree {k : Type*} [Field k] [IsAlgClosed k] {p q : k}
    (hp₀ : p ≠ 0) (hq₀ : q ≠ 0) (hpq : p * q ≠ 1) (hpfin : IsOfFinOrder p)
    (hqfin : IsOfFinOrder q) {V : Type*} [AddCommGroup V] [Module k V]
    [Module (QuantumHeisenberg k p q)ᵐᵒᵖ V] [IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    [IsSimpleModule (QuantumHeisenberg k p q)ᵐᵒᵖ V] :
    FiniteDimensional k V ∧ 1 ≤ Module.finrank k V ∧
      Module.finrank k V ≤ Algebra.piDegree (QuantumHeisenberg k p q) ∧
      Function.Surjective (Algebra.lsmul k k V :
        (QuantumHeisenberg k p q)ᵐᵒᵖ →ₐ[k] Module.End k V) ∧
      Nonempty (((QuantumHeisenberg k p q)ᵐᵒᵖ ⧸
        Module.annihilator (QuantumHeisenberg k p q)ᵐᵒᵖ V) ≃ₐ[k]
        Matrix (Fin (Module.finrank k V)) (Fin (Module.finrank k V)) k) := by
  let _ : IsPrimeRing (QuantumHeisenberg k p q) := qh_isPrimeRing hp₀ hq₀
  have _ : Algebra.IsPI k (QuantumHeisenberg k p q) :=
    (qh_isPI_iff hp₀ hq₀ hpq).mpr ⟨hpfin, hqfin⟩
  exact IsSimpleModule.finrank_le_piDegree_mulOpposite_of_isPrimeRing_of_finiteType k

/-- **Proposition 2.3** (`\label{main}`, attainment part): over an algebraically closed field $k$,
there exists a finite-dimensional simple right $\mathcal{H}_{p,q}$-module attaining
$\dim_k V = \mathrm{PI\text{-}deg}(\mathcal{H}_{p,q})$. -/
theorem qh_exists_isSimpleModule_finrank_eq_piDegree.{u} (k : Type u) [Field k] [IsAlgClosed k]
    {p q : k} (hp₀ : p ≠ 0) (hq₀ : q ≠ 0) (hpq : p * q ≠ 1) (hpfin : IsOfFinOrder p)
    (hqfin : IsOfFinOrder q) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V)
      (_ : Module (QuantumHeisenberg k p q)ᵐᵒᵖ V)
      (_ : IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V),
      FiniteDimensional k V ∧ IsSimpleModule (QuantumHeisenberg k p q)ᵐᵒᵖ V ∧
        Module.finrank k V = Algebra.piDegree (QuantumHeisenberg k p q) := by
  let _ : IsPrimeRing (QuantumHeisenberg k p q) := qh_isPrimeRing hp₀ hq₀
  have _ : Algebra.IsPI k (QuantumHeisenberg k p q) :=
    (qh_isPI_iff hp₀ hq₀ hpq).mpr ⟨hpfin, hqfin⟩
  exact IsPrimeRing.exists_isSimpleRightModule_finrank_eq_piDegree k (A := QuantumHeisenberg k p q)

end PIAlgebra

/-! ### 2. Subsections 6.1–6.2: $z$- and $\theta$-torsion quotients and simple modules -/

section TorsionQuotients

/-- Two-sided ideal $\langle z \rangle$ of `QuantumHeisenberg k p q`. -/
def qhZIdeal (k : Type*) [Field k] (p q : k) : TwoSidedIdeal (QuantumHeisenberg k p q) :=
  TwoSidedIdeal.span {qhZ k p q}

/-- Two-sided ideal $\langle \theta \rangle$ of `QuantumHeisenberg k p q`. -/
def qhThetaIdeal (k : Type*) [Field k] (p q : k) : TwoSidedIdeal (QuantumHeisenberg k p q) :=
  TwoSidedIdeal.span {qhTheta k p q}

private lemma qhSpan_singleton_mem_ker {k A : Type*} [Field k] [Ring A] [Algebra k A] {p q : k}
    (I : TwoSidedIdeal (QuantumHeisenberg k p q)) {w : QuantumHeisenberg k p q}
    (hI : I = TwoSidedIdeal.span {w}) (φ : QuantumHeisenberg k p q →ₐ[k] A) (hw : φ w = 0) :
    ∀ a : QuantumHeisenberg k p q, a ∈ I.asIdeal → φ a = 0 := fun _ ha ↦ by
  rw [hI] at ha
  exact (TwoSidedIdeal.mem_ker _).mp <| (TwoSidedIdeal.span_le.mpr fun _ hu ↦ by
    rcases Set.mem_singleton_iff.mp hu with rfl
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]; exact hw) (TwoSidedIdeal.mem_asIdeal.mp ha)

private lemma qhQuotLift_mk {k A : Type*} [Field k] [Ring A] [Algebra k A] {p q : k}
    (I : TwoSidedIdeal (QuantumHeisenberg k p q))
    (φ : QuantumHeisenberg k p q →ₐ[k] A) (hker : ∀ a ∈ I.asIdeal, φ a = 0)
    (a : QuantumHeisenberg k p q) :
    Ideal.Quotient.liftₐ I.asIdeal φ hker (Ideal.Quotient.mkₐ k I.asIdeal a) = φ a :=
  Ideal.Quotient.liftₐ_apply I.asIdeal φ hker a

/-- **Subsection 6.1** quotient isomorphism
$\mathcal{H}_{p,q}/\langle z\rangle \simeq_k \mathcal{O}_q(k^2)$ sending
$\bar{x} \mapsto y_q$ and $\bar{y} \mapsto x_q$. -/
def qhQuotientZAlgEquiv (k : Type*) [Field k] (p q : k) :
    (QuantumHeisenberg k p q ⧸ (qhZIdeal k p q).asIdeal) ≃ₐ[k] TauCeti.QuantumPlane q :=
  let fwd : (QuantumHeisenberg k p q ⧸ (qhZIdeal k p q).asIdeal) →ₐ[k]
      TauCeti.QuantumPlane q :=
    Ideal.Quotient.liftₐ (qhZIdeal k p q).asIdeal (qhToQuantumPlaneRight k p q)
      (qhSpan_singleton_mem_ker (qhZIdeal k p q) rfl (qhToQuantumPlaneRight k p q)
        (qhToQuantumPlaneRight_map_qhZ k p q))
  let bwd : TauCeti.QuantumPlane q →ₐ[k]
      (QuantumHeisenberg k p q ⧸ (qhZIdeal k p q).asIdeal) :=
    TauCeti.QuantumPlane.lift (Ideal.Quotient.mkₐ k _ (qhY k p q))
      (Ideal.Quotient.mkₐ k _ (qhX k p q)) (by
        rw [← map_mul, ← map_mul, ← map_smul, ← sub_eq_zero, ← map_sub, qhY_mul_qhX_sub,
          Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
        exact TwoSidedIdeal.subset_span rfl)
  AlgEquiv.ofAlgHom fwd bwd
    (TauCeti.QuantumPlane.algHom_ext
      (by
        dsimp only [AlgHom.comp_apply, AlgHom.id_apply, fwd, bwd]
        rw [TauCeti.QuantumPlane.lift_x, qhQuotLift_mk, qhToQuantumPlaneRight_map_qhY])
      (by
        dsimp only [AlgHom.comp_apply, AlgHom.id_apply, fwd, bwd]
        rw [TauCeti.QuantumPlane.lift_y, qhQuotLift_mk, qhToQuantumPlaneRight_map_qhX]))
    (Ideal.Quotient.algHom_ext k <| qhAlgHom_ext
      (by
        dsimp only [AlgHom.comp_apply, AlgHom.id_apply, fwd, bwd]
        rw [qhQuotLift_mk, qhToQuantumPlaneRight_map_qhX, TauCeti.QuantumPlane.lift_y])
      (by
        dsimp only [AlgHom.comp_apply, AlgHom.id_apply, fwd, bwd]
        rw [qhQuotLift_mk, qhToQuantumPlaneRight_map_qhY, TauCeti.QuantumPlane.lift_x])
      (by
        dsimp only [AlgHom.comp_apply, AlgHom.id_apply, fwd, bwd]
        rw [qhQuotLift_mk, qhToQuantumPlaneRight_map_qhZ, map_zero, Ideal.Quotient.mkₐ_eq_mk,
          eq_comm, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
        change qhZ k p q ∈ TwoSidedIdeal.span {qhZ k p q}
        exact TwoSidedIdeal.subset_span rfl))

@[simp] theorem qhQuotientZAlgEquiv_mk_qhX (k : Type*) [Field k] (p q : k) :
    qhQuotientZAlgEquiv k p q (Ideal.Quotient.mk (qhZIdeal k p q).asIdeal (qhX k p q)) =
      TauCeti.QuantumPlane.y q := by
  change qhToQuantumPlaneRight k p q (qhX k p q) = _; exact qhToQuantumPlaneRight_map_qhX k p q

@[simp] theorem qhQuotientZAlgEquiv_mk_qhY (k : Type*) [Field k] (p q : k) :
    qhQuotientZAlgEquiv k p q (Ideal.Quotient.mk (qhZIdeal k p q).asIdeal (qhY k p q)) =
      TauCeti.QuantumPlane.x q := by
  change qhToQuantumPlaneRight k p q (qhY k p q) = _; exact qhToQuantumPlaneRight_map_qhY k p q

@[simp] theorem qhQuotientZAlgEquiv_symm_x (k : Type*) [Field k] (p q : k) :
    (qhQuotientZAlgEquiv k p q).symm (TauCeti.QuantumPlane.x q) =
      Ideal.Quotient.mk (qhZIdeal k p q).asIdeal (qhY k p q) :=
  (qhQuotientZAlgEquiv k p q).injective (by simp)

@[simp] theorem qhQuotientZAlgEquiv_symm_y (k : Type*) [Field k] (p q : k) :
    (qhQuotientZAlgEquiv k p q).symm (TauCeti.QuantumPlane.y q) =
      Ideal.Quotient.mk (qhZIdeal k p q).asIdeal (qhX k p q) :=
  (qhQuotientZAlgEquiv k p q).injective (by simp)

private def qhToQuantumPlaneLeft {k : Type*} [Field k] {p : k} (hp : p ≠ 0) (q : k) :
    QuantumHeisenberg k p q →ₐ[k] TauCeti.QuantumPlane p :=
  qhLiftAlgHom (TauCeti.QuantumPlane.x p) (TauCeti.QuantumPlane.y p)
    ((p⁻¹ - q) • (TauCeti.QuantumPlane.x p * TauCeti.QuantumPlane.y p))
    (by
      calc (p⁻¹ - q) • (TauCeti.QuantumPlane.x p * TauCeti.QuantumPlane.y p) *
            TauCeti.QuantumPlane.x p
          = (p⁻¹ - q) • (TauCeti.QuantumPlane.x p *
              (p⁻¹ • (p • (TauCeti.QuantumPlane.y p * TauCeti.QuantumPlane.x p)))) := by
            rw [smul_mul_assoc, mul_assoc, smul_smul, inv_mul_cancel₀ hp, one_smul]
        _ = p⁻¹ • (TauCeti.QuantumPlane.x p *
              ((p⁻¹ - q) • (TauCeti.QuantumPlane.x p * TauCeti.QuantumPlane.y p))) := by
            rw [← TauCeti.QuantumPlane.x_mul_y, mul_smul_comm, smul_comm (p⁻¹ - q) p⁻¹,
              ← mul_smul_comm])
    (by
      calc (p⁻¹ - q) • (TauCeti.QuantumPlane.x p * TauCeti.QuantumPlane.y p) *
            TauCeti.QuantumPlane.y p
          = (p⁻¹ - q) • (p • (TauCeti.QuantumPlane.y p * TauCeti.QuantumPlane.x p) *
              TauCeti.QuantumPlane.y p) := by
            rw [smul_mul_assoc, ← TauCeti.QuantumPlane.x_mul_y]
        _ = p • (TauCeti.QuantumPlane.y p *
              ((p⁻¹ - q) • (TauCeti.QuantumPlane.x p * TauCeti.QuantumPlane.y p))) := by
            rw [smul_mul_assoc, mul_assoc, mul_smul_comm, smul_comm])
    (by
      have hyx : TauCeti.QuantumPlane.y p * TauCeti.QuantumPlane.x p =
          p⁻¹ • (TauCeti.QuantumPlane.x p * TauCeti.QuantumPlane.y p) := by
        calc TauCeti.QuantumPlane.y p * TauCeti.QuantumPlane.x p
            = (p⁻¹ * p) • (TauCeti.QuantumPlane.y p * TauCeti.QuantumPlane.x p) := by
              rw [inv_mul_cancel₀ hp, one_smul]
          _ = p⁻¹ • (TauCeti.QuantumPlane.x p * TauCeti.QuantumPlane.y p) := by
              rw [mul_smul, TauCeti.QuantumPlane.x_mul_y]
      rw [hyx, ← sub_smul])

private lemma qhToQuantumPlaneLeft_map_qhX {k : Type*} [Field k] {p : k} (hp : p ≠ 0) (q : k) :
    qhToQuantumPlaneLeft hp q (qhX k p q) = TauCeti.QuantumPlane.x p :=
  qhLiftAlgHom_qhX ..

private lemma qhToQuantumPlaneLeft_map_qhY {k : Type*} [Field k] {p : k} (hp : p ≠ 0) (q : k) :
    qhToQuantumPlaneLeft hp q (qhY k p q) = TauCeti.QuantumPlane.y p :=
  qhLiftAlgHom_qhY ..

private lemma qhToQuantumPlaneLeft_map_qhZ {k : Type*} [Field k] {p : k} (hp : p ≠ 0) (q : k) :
    qhToQuantumPlaneLeft hp q (qhZ k p q) =
      (p⁻¹ - q) • (TauCeti.QuantumPlane.x p * TauCeti.QuantumPlane.y p) :=
  qhLiftAlgHom_qhZ ..

private lemma qhToQuantumPlaneLeft_map_qhTheta {k : Type*} [Field k] {p : k} (hp : p ≠ 0) (q : k) :
    qhToQuantumPlaneLeft hp q (qhTheta k p q) = 0 := by
  rw [qhTheta_def, map_sub, map_mul, map_smul, map_mul,
    qhToQuantumPlaneLeft_map_qhY, qhToQuantumPlaneLeft_map_qhX]
  calc TauCeti.QuantumPlane.y p * TauCeti.QuantumPlane.x p -
        p⁻¹ • (TauCeti.QuantumPlane.x p * TauCeti.QuantumPlane.y p)
      = p⁻¹ • (p • (TauCeti.QuantumPlane.y p * TauCeti.QuantumPlane.x p)) -
        p⁻¹ • (TauCeti.QuantumPlane.x p * TauCeti.QuantumPlane.y p) := by
        rw [smul_smul, inv_mul_cancel₀ hp, one_smul]
    _ = 0 := by rw [← TauCeti.QuantumPlane.x_mul_y, sub_self]

private lemma qhToQuantumPlaneLeft_surjective {k : Type*} [Field k] {p : k} (hp : p ≠ 0) (q : k) :
    Function.Surjective (qhToQuantumPlaneLeft hp q) := fun w ↦ by
  have hw : w ∈ Algebra.adjoin k ({TauCeti.QuantumPlane.x p, TauCeti.QuantumPlane.y p} :
      Set (TauCeti.QuantumPlane p)) := by
    rw [quantumPlane_adjoin_eq_top]; trivial
  have hmem : w ∈ (qhToQuantumPlaneLeft hp q).range :=
    (Algebra.adjoin_le_iff.mpr fun u hu ↦ by
      rcases hu with rfl | rfl
      · exact ⟨qhX k p q, qhToQuantumPlaneLeft_map_qhX hp q⟩
      · exact ⟨qhY k p q, qhToQuantumPlaneLeft_map_qhY hp q⟩) hw
  exact hmem

/-- **Subsection 6.2** quotient isomorphism
$\mathcal{H}_{p,q}/\langle \theta\rangle \simeq_k \mathcal{O}_p(k^2)$ for $p \ne 0$, sending
$\bar{x} \mapsto x_p$ and $\bar{y} \mapsto y_p$. -/
def qhQuotientThetaAlgEquiv {k : Type*} [Field k] {p : k} (hp : p ≠ 0) (q : k) :
    (QuantumHeisenberg k p q ⧸ (qhThetaIdeal k p q).asIdeal) ≃ₐ[k] TauCeti.QuantumPlane p :=
  let fwd : (QuantumHeisenberg k p q ⧸ (qhThetaIdeal k p q).asIdeal) →ₐ[k]
      TauCeti.QuantumPlane p :=
    Ideal.Quotient.liftₐ (qhThetaIdeal k p q).asIdeal (qhToQuantumPlaneLeft hp q)
      (qhSpan_singleton_mem_ker (qhThetaIdeal k p q) rfl (qhToQuantumPlaneLeft hp q)
        (qhToQuantumPlaneLeft_map_qhTheta hp q))
  let bwd : TauCeti.QuantumPlane p →ₐ[k]
      (QuantumHeisenberg k p q ⧸ (qhThetaIdeal k p q).asIdeal) :=
    TauCeti.QuantumPlane.lift (Ideal.Quotient.mkₐ k _ (qhX k p q))
      (Ideal.Quotient.mkₐ k _ (qhY k p q)) (by
        have hmk : Ideal.Quotient.mkₐ k (qhThetaIdeal k p q).asIdeal (qhTheta k p q) = 0 := by
          rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
          exact TwoSidedIdeal.subset_span rfl
        rw [qhTheta_def, map_sub, map_mul, map_smul, map_mul] at hmk
        calc Ideal.Quotient.mkₐ k (qhThetaIdeal k p q).asIdeal (qhX k p q) *
              Ideal.Quotient.mkₐ k (qhThetaIdeal k p q).asIdeal (qhY k p q)
            = p • (p⁻¹ • (Ideal.Quotient.mkₐ k (qhThetaIdeal k p q).asIdeal (qhX k p q) *
                Ideal.Quotient.mkₐ k (qhThetaIdeal k p q).asIdeal (qhY k p q))) := by
              rw [smul_smul, mul_inv_cancel₀ hp, one_smul]
          _ = p • (Ideal.Quotient.mkₐ k (qhThetaIdeal k p q).asIdeal (qhY k p q) *
                Ideal.Quotient.mkₐ k (qhThetaIdeal k p q).asIdeal (qhX k p q)) := by
              rw [sub_eq_zero.mp hmk])
  AlgEquiv.ofAlgHom fwd bwd
    (TauCeti.QuantumPlane.algHom_ext
      (by
        dsimp only [AlgHom.comp_apply, AlgHom.id_apply, fwd, bwd]
        rw [TauCeti.QuantumPlane.lift_x, qhQuotLift_mk, qhToQuantumPlaneLeft_map_qhX])
      (by
        dsimp only [AlgHom.comp_apply, AlgHom.id_apply, fwd, bwd]
        rw [TauCeti.QuantumPlane.lift_y, qhQuotLift_mk, qhToQuantumPlaneLeft_map_qhY]))
    (Ideal.Quotient.algHom_ext k <| qhAlgHom_ext
      (by
        dsimp only [AlgHom.comp_apply, AlgHom.id_apply, fwd, bwd]
        rw [qhQuotLift_mk, qhToQuantumPlaneLeft_map_qhX, TauCeti.QuantumPlane.lift_x])
      (by
        dsimp only [AlgHom.comp_apply, AlgHom.id_apply, fwd, bwd]
        rw [qhQuotLift_mk, qhToQuantumPlaneLeft_map_qhY, TauCeti.QuantumPlane.lift_y])
      (by
        dsimp only [AlgHom.comp_apply, AlgHom.id_apply, fwd, bwd]
        rw [qhQuotLift_mk, qhToQuantumPlaneLeft_map_qhZ, map_smul, map_mul,
          TauCeti.QuantumPlane.lift_x, TauCeti.QuantumPlane.lift_y,
          ← map_mul, ← map_smul, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
        have hneg : (p⁻¹ - q) • (qhX k p q * qhY k p q) - qhZ k p q = -(qhTheta k p q) := by
          rw [qhTheta_eq_xy_add_z, neg_add, sub_eq_add_neg, ← neg_smul, neg_sub]
        rw [hneg, TwoSidedIdeal.mem_asIdeal]
        exact (qhThetaIdeal k p q).neg_mem
          (by change qhTheta k p q ∈ TwoSidedIdeal.span {qhTheta k p q}
              exact TwoSidedIdeal.subset_span rfl)))

@[simp] theorem qhQuotientThetaAlgEquiv_mk_qhX {k : Type*} [Field k] {p : k} (hp : p ≠ 0)
    (q : k) :
    qhQuotientThetaAlgEquiv hp q (Ideal.Quotient.mk (qhThetaIdeal k p q).asIdeal (qhX k p q)) =
      TauCeti.QuantumPlane.x p := by
  change qhToQuantumPlaneLeft hp q (qhX k p q) = _; exact qhToQuantumPlaneLeft_map_qhX hp q

@[simp] theorem qhQuotientThetaAlgEquiv_mk_qhY {k : Type*} [Field k] {p : k} (hp : p ≠ 0)
    (q : k) :
    qhQuotientThetaAlgEquiv hp q (Ideal.Quotient.mk (qhThetaIdeal k p q).asIdeal (qhY k p q)) =
      TauCeti.QuantumPlane.y p := by
  change qhToQuantumPlaneLeft hp q (qhY k p q) = _; exact qhToQuantumPlaneLeft_map_qhY hp q

@[simp] theorem qhQuotientThetaAlgEquiv_symm_x {k : Type*} [Field k] {p : k} (hp : p ≠ 0)
    (q : k) :
    (qhQuotientThetaAlgEquiv hp q).symm (TauCeti.QuantumPlane.x p) =
      Ideal.Quotient.mk (qhThetaIdeal k p q).asIdeal (qhX k p q) :=
  (qhQuotientThetaAlgEquiv hp q).injective (by simp)

@[simp] theorem qhQuotientThetaAlgEquiv_symm_y {k : Type*} [Field k] {p : k} (hp : p ≠ 0)
    (q : k) :
    (qhQuotientThetaAlgEquiv hp q).symm (TauCeti.QuantumPlane.y p) =
      Ideal.Quotient.mk (qhThetaIdeal k p q).asIdeal (qhY k p q) :=
  (qhQuotientThetaAlgEquiv hp q).injective (by simp)

/-- PI degree of $\mathcal{H}_{p,q}/\langle z\rangle$ equals $n$ when $q$ is a primitive $n$-th
root of unity ($0 < n$). -/
theorem qhQuotientZ_piDegree_eq {k : Type*} [Field k] (p : k) {q : k} {n : ℕ} (hn : 0 < n)
    (hq : IsPrimitiveRoot q n) :
    Algebra.piDegree (QuantumHeisenberg k p q ⧸ (qhZIdeal k p q).asIdeal) = n := by
  rw [(qhQuotientZAlgEquiv k p q).toRingEquiv.piDegree_eq, quantumPlane_piDegree_eq hn hq]

/-- PI degree of $\mathcal{H}_{p,q}/\langle \theta\rangle$ equals $m$ when $p$ is a primitive
$m$-th root of unity ($0 < m$). -/
theorem qhQuotientTheta_piDegree_eq {k : Type*} [Field k] {p : k} (q : k) {m : ℕ} (hm : 0 < m)
    (hp : IsPrimitiveRoot p m) :
    Algebra.piDegree (QuantumHeisenberg k p q ⧸ (qhThetaIdeal k p q).asIdeal) = m := by
  rw [(qhQuotientThetaAlgEquiv (hp.ne_zero hm.ne') q).toRingEquiv.piDegree_eq,
    quantumPlane_piDegree_eq hm hp]

private def qhRightToEndOp (k : Type*) [Field k] (p q : k) (V : Type*) [AddCommGroup V]
    [Module k V] [Module (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    [IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V] :
    QuantumHeisenberg k p q →ₐ[k] (Module.End k V)ᵐᵒᵖ :=
  { toFun := fun a ↦ MulOpposite.op
      { toFun := fun v ↦ MulOpposite.op a • v
        map_add' := fun u v ↦ smul_add (MulOpposite.op a) u v
        map_smul' := fun s v ↦ by
          rw [← algebraMap_smul (QuantumHeisenberg k p q)ᵐᵒᵖ s v, ← mul_smul,
            ← Algebra.commutes s (MulOpposite.op a), mul_smul, algebraMap_smul]; rfl }
    map_one' := MulOpposite.unop_injective <| LinearMap.ext fun _ ↦ by simp [MulOpposite.unop_op]
    map_mul' := fun _ _ ↦ MulOpposite.unop_injective <| LinearMap.ext fun _ ↦ by
      simp [MulOpposite.op_mul, mul_smul]
    map_zero' := MulOpposite.unop_injective <| LinearMap.ext fun _ ↦ by simp [MulOpposite.unop_op]
    map_add' := fun _ _ ↦ MulOpposite.unop_injective <| LinearMap.ext fun _ ↦ by
      simp [MulOpposite.op_add, add_smul]
    commutes' := fun s ↦ MulOpposite.unop_injective <| LinearMap.ext fun v ↦ by
      change MulOpposite.op (algebraMap k (QuantumHeisenberg k p q) s) • v = s • v
      rw [← MulOpposite.algebraMap_apply, algebraMap_smul] }

private lemma qh_mem_span_singleton_smul_eq_zero {k : Type*} [Field k] {p q : k}
    {a : QuantumHeisenberg k p q} {V : Type*} [AddCommGroup V] [Module k V]
    [Module (QuantumHeisenberg k p q)ᵐᵒᵖ V] [IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    (ha : ∀ v : V, MulOpposite.op a • v = 0) :
    ∀ w ∈ (TwoSidedIdeal.span {a}).asIdeal, ∀ v : V, MulOpposite.op w • v = 0 := fun w hw v ↦ by
  let φ := qhRightToEndOp k p q V
  have hsp : (TwoSidedIdeal.span {a} : TwoSidedIdeal (QuantumHeisenberg k p q)) ≤
      TwoSidedIdeal.ker φ.toRingHom.toNonUnitalRingHom := by
    rw [TwoSidedIdeal.span_le]; rintro _ rfl
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
    exact MulOpposite.unop_injective <| LinearMap.ext fun u ↦ ha u
  have hmem := (TwoSidedIdeal.mem_ker _).mp (hsp (TwoSidedIdeal.mem_asIdeal.mp hw))
  exact DFunLike.congr_fun (congrArg MulOpposite.unop hmem) v

private lemma qh_isSimpleModule_of_exists_act {R S : Type*} [Ring R] [Ring S] {V : Type*}
    [AddCommGroup V] (mR : Module Rᵐᵒᵖ V) (mS : Module Sᵐᵒᵖ V) [IsSimpleModule Sᵐᵒᵖ V]
    (hact : ∀ s : S, ∃ r : R, ∀ v : V,
      mS.smul (MulOpposite.op s) v = mR.smul (MulOpposite.op r) v) :
    let _ := mR; IsSimpleModule Rᵐᵒᵖ V := by
  let _ := mR
  have _ : Nontrivial V := IsSimpleModule.nontrivial Sᵐᵒᵖ V
  refine { toIsSimpleOrder := { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩, eq_bot_or_eq_top := ?_ } }
  intro W
  let W' : Submodule Sᵐᵒᵖ V :=
    { carrier := {v : V | v ∈ W}
      zero_mem' := W.zero_mem
      add_mem' := fun ha hb ↦ W.add_mem ha hb
      smul_mem' := fun u v hv ↦ by
        obtain ⟨s, rfl⟩ := MulOpposite.op_surjective u
        obtain ⟨r, hr⟩ := hact s
        have hw := W.smul_mem (MulOpposite.op r) hv
        change mR.smul (MulOpposite.op r) v ∈ W at hw
        change mS.smul (MulOpposite.op s) v ∈ W; rwa [hr] }
  rcases eq_bot_or_eq_top W' with hbot | htop
  · exact Or.inl (le_bot_iff.mp fun v hv ↦ by
      have hv' : v ∈ W' := hv; rwa [hbot, Submodule.mem_bot] at hv')
  · exact Or.inr (Submodule.eq_top_iff'.mpr fun v ↦ by
      have hv' : v ∈ W' := by rw [htop]; trivial
      exact hv')

private lemma qh_pullback_simple_and_torsion {k : Type*} [Field k] {p q c : k}
    (φ : QuantumHeisenberg k p q →ₐ[k] TauCeti.QuantumPlane c) {V : Type*} [AddCommGroup V]
    [Module k V] [mQP : Module (TauCeti.QuantumPlane c)ᵐᵒᵖ V]
    [IsScalarTower k (TauCeti.QuantumPlane c)ᵐᵒᵖ V]
    (hVsimp : IsSimpleModule (TauCeti.QuantumPlane c)ᵐᵒᵖ V) (hφ : Function.Surjective φ)
    {t : QuantumHeisenberg k p q} (ht : φ t = 0) {aX aY : QuantumHeisenberg k p q}
    (haX : φ aX = TauCeti.QuantumPlane.x c) (haY : φ aY = TauCeti.QuantumPlane.y c)
    (hxtf : IsElemRightTorsionFree (TauCeti.QuantumPlane.x c) V)
    (hytf : IsElemRightTorsionFree (TauCeti.QuantumPlane.y c) V) :
    ∃ (mQH : Module (QuantumHeisenberg k p q)ᵐᵒᵖ V)
      (_ : let _ := mQH; IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V),
      let _ := mQH; IsSimpleModule (QuantumHeisenberg k p q)ᵐᵒᵖ V ∧ IsElemRightTorsion t V ∧
        IsElemRightTorsionFree aX V ∧ IsElemRightTorsionFree aY V := by
  let act : (QuantumHeisenberg k p q)ᵐᵒᵖ →+* Module.End k V :=
    (Algebra.lsmul k k V : (TauCeti.QuantumPlane c)ᵐᵒᵖ →ₐ[k] Module.End k V).toRingHom.comp
      φ.toRingHom.op
  let mQH : Module (QuantumHeisenberg k p q)ᵐᵒᵖ V := Module.compHom V act
  have htower : let _ := mQH; IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V := by
    let _ := mQH; refine ⟨fun s u v ↦ ?_⟩
    change MulOpposite.op (φ (s • u.unop)) • v = s • (MulOpposite.op (φ u.unop) • v)
    rw [map_smul, MulOpposite.op_smul, smul_assoc]
  have hact : ∀ (a : QuantumHeisenberg k p q) (v : V),
      mQH.smul (MulOpposite.op a) v = mQP.smul (MulOpposite.op (φ a)) v := fun _ _ ↦ rfl
  have hsimp : let _ := mQH; IsSimpleModule (QuantumHeisenberg k p q)ᵐᵒᵖ V :=
    qh_isSimpleModule_of_exists_act mQH mQP fun s ↦
      let ⟨a, ha⟩ := hφ s; ⟨a, fun v ↦ by rw [← ha, hact]⟩
  have htor : let _ := mQH; IsElemRightTorsion t V := by
    let _ := mQH; refine isElemRightTorsion_iff.mpr fun v ↦ ⟨1, ?_⟩
    change mQH.smul (MulOpposite.op (t ^ 1)) v = 0
    rw [pow_one, hact, ht]; exact zero_smul _ v
  have htf : ∀ {a : QuantumHeisenberg k p q} {u : TauCeti.QuantumPlane c},
      φ a = u → IsElemRightTorsionFree u V →
      let _ := mQH; IsElemRightTorsionFree a V := fun {a u} hau hutf ↦ by
    let _ := mQH; refine isElemRightTorsionFree_iff.mpr fun v ⟨m, hm⟩ ↦ ?_
    have hp : MulOpposite.op (u ^ m) • v = 0 := by
      change mQP.smul (MulOpposite.op (u ^ m)) v = 0
      rw [← hau, ← map_pow, ← hact]; exact hm
    exact isElemRightTorsionFree_iff.mp hutf v ⟨m, hp⟩
  exact ⟨mQH, htower, hsimp, htor, htf haX hxtf, htf haY hytf⟩

private lemma qh_torsion_finrank_of_quotient {k : Type*} [Field k] [IsAlgClosed k] {p q c : k}
    {r : ℕ} (hr : 0 < r) (hc : IsPrimitiveRoot c r) (I : TwoSidedIdeal (QuantumHeisenberg k p q))
    (e : (QuantumHeisenberg k p q ⧸ I.asIdeal) ≃ₐ[k] TauCeti.QuantumPlane c)
    (aX aY : QuantumHeisenberg k p q)
    (haX : e (Ideal.Quotient.mk I.asIdeal aX) = TauCeti.QuantumPlane.x c)
    (haY : e (Ideal.Quotient.mk I.asIdeal aY) = TauCeti.QuantumPlane.y c)
    (hPair : (aX = qhX k p q ∧ aY = qhY k p q) ∨ (aX = qhY k p q ∧ aY = qhX k p q))
    {V : Type*} [AddCommGroup V] [Module k V] [mQH : Module (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    [IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    [IsSimpleModule (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    (hI : ∀ w ∈ I.asIdeal, ∀ v : V, MulOpposite.op w • v = 0) :
    (IsElemRightTorsion (qhX k p q) V ∨ IsElemRightTorsion (qhY k p q) V →
      Module.finrank k V = 1) ∧
    (IsElemRightTorsionFree (qhX k p q) V ∧ IsElemRightTorsionFree (qhY k p q) V →
      Module.finrank k V = r) ∧ (Module.finrank k V = 1 ∨ Module.finrank k V = r) := by
  let toEndOp := qhRightToEndOp k p q V
  have hker : ∀ a ∈ I.asIdeal, toEndOp a = 0 := fun a ha ↦
    MulOpposite.unop_injective <| LinearMap.ext fun v ↦ hI a ha v
  let actOp : TauCeti.QuantumPlane c →ₐ[k] (Module.End k V)ᵐᵒᵖ :=
    (Ideal.Quotient.liftₐ I.asIdeal toEndOp hker).comp e.symm.toAlgHom
  let act : (TauCeti.QuantumPlane c)ᵐᵒᵖ →ₐ[k] Module.End k V :=
    { toFun := fun u ↦ (actOp u.unop).unop
      map_one' := by simp, map_mul' := fun _ _ ↦ by simp,
      map_zero' := by simp, map_add' := fun _ _ ↦ by simp
      commutes' := fun s ↦ by
        change (actOp (algebraMap k _ s)).unop = algebraMap k _ s; rw [actOp.commutes s]; rfl }
  let mQP : Module (TauCeti.QuantumPlane c)ᵐᵒᵖ V := Module.compHom V act.toRingHom
  have htower : let _ := mQP; IsScalarTower k (TauCeti.QuantumPlane c)ᵐᵒᵖ V := by
    let _ := mQP; exact ⟨fun s u v ↦ by
      change act (s • u) v = s • act u v; rw [map_smul, LinearMap.smul_apply]⟩
  have hact_qh : ∀ (w : QuantumHeisenberg k p q) (v : V),
      mQP.smul (MulOpposite.op (e (Ideal.Quotient.mk I.asIdeal w))) v =
        mQH.smul (MulOpposite.op w) v := fun w v ↦ by
    change ((Ideal.Quotient.liftₐ I.asIdeal toEndOp hker)
      (e.symm (e (Ideal.Quotient.mk I.asIdeal w)))).unop v = _
    rw [e.symm_apply_apply, Ideal.Quotient.liftₐ_apply]; rfl
  have hsimp : let _ := mQP; IsSimpleModule (TauCeti.QuantumPlane c)ᵐᵒᵖ V :=
    qh_isSimpleModule_of_exists_act mQP mQH fun w ↦
      ⟨e (Ideal.Quotient.mk I.asIdeal w), fun v ↦ (hact_qh w v).symm⟩
  have hpow_eq : ∀ (a : QuantumHeisenberg k p q) (u : TauCeti.QuantumPlane c),
      e (Ideal.Quotient.mk I.asIdeal a) = u → ∀ (m : ℕ) (v : V),
      mQP.smul (MulOpposite.op (u ^ m)) v = mQH.smul (MulOpposite.op (a ^ m)) v :=
    fun a u hau m v ↦ by
      have hp : e (Ideal.Quotient.mk I.asIdeal (a ^ m)) = u ^ m := by rw [map_pow, map_pow, hau]
      rw [← hp, hact_qh]
  have htor_eq : ∀ {a : QuantumHeisenberg k p q} {u : TauCeti.QuantumPlane c},
      e (Ideal.Quotient.mk I.asIdeal a) = u →
      ((let _ := mQP; IsElemRightTorsion u V) ↔ IsElemRightTorsion a V) := fun {a u} hau ↦ by
    let _ := mQP; simp only [isElemRightTorsion_iff]; refine ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
    · obtain ⟨m, hm⟩ := h v; exact ⟨m, by
        change mQP.smul (MulOpposite.op (u ^ m)) v = 0 at hm; rwa [hpow_eq a u hau] at hm⟩
    · obtain ⟨m, hm⟩ := h v; exact ⟨m, by
        change mQP.smul (MulOpposite.op (u ^ m)) v = 0; rw [hpow_eq a u hau]; exact hm⟩
  have htf_eq : ∀ {a : QuantumHeisenberg k p q} {u : TauCeti.QuantumPlane c},
      e (Ideal.Quotient.mk I.asIdeal a) = u →
      ((let _ := mQP; IsElemRightTorsionFree u V) ↔ IsElemRightTorsionFree a V) :=
    fun {a u} hau ↦ by
      let _ := mQP; simp only [isElemRightTorsionFree_iff]
      refine ⟨fun h v ⟨m, hm⟩ ↦ ?_, fun h v ⟨m, hm⟩ ↦ ?_⟩
      · exact h v ⟨m, by
          change mQP.smul (MulOpposite.op (u ^ m)) v = 0; rw [hpow_eq a u hau]; exact hm⟩
      · exact h v ⟨m, by
          change mQP.smul (MulOpposite.op (u ^ m)) v = 0 at hm; rwa [hpow_eq a u hau] at hm⟩
  let _ := mQP
  obtain ⟨h1, h2, h3⟩ := quantumPlane_isSimpleModule_finrank hr hc (V := V)
  rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨fun ht ↦ h1 (ht.elim (Or.inl ∘ (htor_eq haX).mpr) (Or.inr ∘ (htor_eq haY).mpr)),
      fun htf ↦ h2 ⟨(htf_eq haX).mpr htf.1, (htf_eq haY).mpr htf.2⟩, h3⟩
  · exact ⟨fun ht ↦ h1 (ht.elim (Or.inr ∘ (htor_eq haY).mpr) (Or.inl ∘ (htor_eq haX).mpr)),
      fun htf ↦ h2 ⟨(htf_eq haX).mpr htf.2, (htf_eq haY).mpr htf.1⟩, h3⟩

/-- **Subsection 6.1**: over an algebraically closed field $k$, any simple $z$-torsion right
$\mathcal{H}_{p,q}$-module $V$ ($p \ne 0$, $q$ a primitive $n$-th root of unity with $0 < n$)
has $\dim_k V = 1$ (if $x$- or $y$-torsion) or $\dim_k V = n$ (if $x, y$-torsionfree). -/
theorem qh_zTorsion_isSimpleModule_finrank {k : Type*} [Field k] [IsAlgClosed k] {p q : k}
    (hp₀ : p ≠ 0) {n : ℕ} (hn : 0 < n) (hq : IsPrimitiveRoot q n) {V : Type*} [AddCommGroup V]
    [Module k V] [Module (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    [IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    [IsSimpleModule (QuantumHeisenberg k p q)ᵐᵒᵖ V] (hz : IsElemRightTorsion (qhZ k p q) V) :
    (IsElemRightTorsion (qhX k p q) V ∨ IsElemRightTorsion (qhY k p q) V →
      Module.finrank k V = 1) ∧
    (IsElemRightTorsionFree (qhX k p q) V ∧ IsElemRightTorsionFree (qhY k p q) V →
      Module.finrank k V = n) ∧ (Module.finrank k V = 1 ∨ Module.finrank k V = n) :=
  qh_torsion_finrank_of_quotient hn hq (qhZIdeal k p q) (qhQuotientZAlgEquiv k p q)
    (qhY k p q) (qhX k p q) (qhQuotientZAlgEquiv_mk_qhY k p q)
    (qhQuotientZAlgEquiv_mk_qhX k p q) (Or.inr ⟨rfl, rfl⟩)
    (qh_mem_span_singleton_smul_eq_zero
      ((isElemRightTorsion_iff_forall_smul_eq_zero (isNormalElement_qhZ hp₀)).mp hz))

/-- **Subsection 6.2**: over an algebraically closed field $k$, any simple $\theta$-torsion right
$\mathcal{H}_{p,q}$-module $V$ ($q \ne 0$, $p$ a primitive $m$-th root of unity with $0 < m$)
has $\dim_k V = 1$ (if $x$- or $y$-torsion) or $\dim_k V = m$ (if $x, y$-torsionfree). -/
theorem qh_thetaTorsion_isSimpleModule_finrank {k : Type*} [Field k] [IsAlgClosed k] {p q : k}
    (hq₀ : q ≠ 0) {m : ℕ} (hm : 0 < m) (hp : IsPrimitiveRoot p m) {V : Type*} [AddCommGroup V]
    [Module k V] [Module (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    [IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    [IsSimpleModule (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    (htheta : IsElemRightTorsion (qhTheta k p q) V) :
    (IsElemRightTorsion (qhX k p q) V ∨ IsElemRightTorsion (qhY k p q) V →
      Module.finrank k V = 1) ∧
    (IsElemRightTorsionFree (qhX k p q) V ∧ IsElemRightTorsionFree (qhY k p q) V →
      Module.finrank k V = m) ∧ (Module.finrank k V = 1 ∨ Module.finrank k V = m) :=
  qh_torsion_finrank_of_quotient hm hp (qhThetaIdeal k p q)
    (qhQuotientThetaAlgEquiv (hp.ne_zero hm.ne') q) (qhX k p q) (qhY k p q)
    (qhQuotientThetaAlgEquiv_mk_qhX (hp.ne_zero hm.ne') q)
    (qhQuotientThetaAlgEquiv_mk_qhY (hp.ne_zero hm.ne') q) (Or.inl ⟨rfl, rfl⟩)
    (qh_mem_span_singleton_smul_eq_zero ((isElemRightTorsion_iff_forall_smul_eq_zero
      (isNormalElement_qhTheta (hp.ne_zero hm.ne') hq₀)).mp htheta))

/-- **Subsection 6.1** existence: when $q$ is a primitive $n$-th root of unity ($0 < n$), there
exists an $n$-dimensional $z$-torsion, $x, y$-torsionfree simple right $\mathcal{H}_{p,q}$-module
pulled back along $\mathcal{H}_{p,q} \twoheadrightarrow \mathcal{O}_q(k^2)$. -/
theorem qh_exists_zTorsion_simpleModule_finrank_eq.{u} (k : Type u) [Field k] (p : k) {q : k}
    {n : ℕ} (hn : 0 < n) (hq : IsPrimitiveRoot q n) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V)
      (_ : Module (QuantumHeisenberg k p q)ᵐᵒᵖ V)
      (_ : IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V),
      FiniteDimensional k V ∧ IsSimpleModule (QuantumHeisenberg k p q)ᵐᵒᵖ V ∧
        IsElemRightTorsion (qhZ k p q) V ∧ IsElemRightTorsionFree (qhX k p q) V ∧
        IsElemRightTorsionFree (qhY k p q) V ∧ Module.finrank k V = n := by
  let V₀ := qpSimpleMod q hn hq; let φ := qhToQuantumPlaneRight k p q
  obtain ⟨mQH, htower, hsimp, hz, hy, hx⟩ := qh_pullback_simple_and_torsion φ
    qpSimpleMod_isSimpleModule (qhToQuantumPlaneRight_surjective k p q)
    (qhLiftAlgHom_qhZ .. : φ (qhZ k p q) = 0)
    (qhLiftAlgHom_qhY .. : φ (qhY k p q) = TauCeti.QuantumPlane.x q)
    (qhLiftAlgHom_qhX .. : φ (qhX k p q) = TauCeti.QuantumPlane.y q)
    qpSimpleMod_x_isElemRightTorsionFree qpSimpleMod_y_isElemRightTorsionFree
  exact ⟨V₀, inferInstance, inferInstance, mQH, htower,
    inferInstance, hsimp, hz, hx, hy, qpSimpleMod_finrank q hn hq⟩

/-- **Subsection 6.2** existence: when $p$ is a primitive $m$-th root of unity ($0 < m$), there
exists an $m$-dimensional $\theta$-torsion, $x, y$-torsionfree simple right
$\mathcal{H}_{p,q}$-module pulled back along
$\mathcal{H}_{p,q} \twoheadrightarrow \mathcal{O}_p(k^2)$. -/
theorem qh_exists_thetaTorsion_simpleModule_finrank_eq.{u} (k : Type u) [Field k] {p : k} (q : k)
    {m : ℕ} (hm : 0 < m) (hp : IsPrimitiveRoot p m) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V)
      (_ : Module (QuantumHeisenberg k p q)ᵐᵒᵖ V)
      (_ : IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V),
      FiniteDimensional k V ∧ IsSimpleModule (QuantumHeisenberg k p q)ᵐᵒᵖ V ∧
        IsElemRightTorsion (qhTheta k p q) V ∧ IsElemRightTorsionFree (qhX k p q) V ∧
        IsElemRightTorsionFree (qhY k p q) V ∧ Module.finrank k V = m := by
  have hp₀ : p ≠ 0 := hp.ne_zero hm.ne'
  let V₀ := qpSimpleMod p hm hp; let φ := qhToQuantumPlaneLeft hp₀ q
  obtain ⟨mQH, htower, hsimp, hth, hx, hy⟩ := qh_pullback_simple_and_torsion φ
    qpSimpleMod_isSimpleModule (qhToQuantumPlaneLeft_surjective hp₀ q)
    (qhToQuantumPlaneLeft_map_qhTheta hp₀ q)
    (qhLiftAlgHom_qhX .. : φ (qhX k p q) = TauCeti.QuantumPlane.x p)
    (qhLiftAlgHom_qhY .. : φ (qhY k p q) = TauCeti.QuantumPlane.y p)
    qpSimpleMod_x_isElemRightTorsionFree qpSimpleMod_y_isElemRightTorsionFree
  exact ⟨V₀, inferInstance, inferInstance, mQH, htower,
    inferInstance, hsimp, hth, hx, hy, qpSimpleMod_finrank p hm hp⟩

end TorsionQuotients

end Papers.arxiv_2402_03793
