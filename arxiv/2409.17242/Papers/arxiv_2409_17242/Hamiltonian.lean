module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher L. Baldwin, "Sub-ballistic
   operator growth in spin chains with heavy-tailed random fields", arXiv:2409.17242 (v1),
   https://arxiv.org/abs/2409.17242, DOI: https://doi.org/10.1103/PhysRevB.111.184204. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17242.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Transformed Hamiltonian, Local Block Decomposition, and Norm-Derivative Bounds

This module develops the field-removal transformation and local site-$j$ block decomposition of
a `DisorderedSpinChain N d` around any interior site $0 < j < N - 1$ (`arXiv:2409.17242v1`,
Sec. III.A). It proves the spectral expansion of `siteFieldUnitary`, connects `transformedWeight`
to `lrWeight` via time reversal, splits $\overline{H}(s) = \overline{H}_{\mathrm{fix}, j}(s) +
\overline{H}_{\mathrm{osc}, j}(s)$, decomposes the outer bonds into left (`< j`) and right
(`> j`) pieces for Sec. III.B, and establishes the operator-norm and $C^1$ time-derivative bounds
for $\overline{H}_B^{ac}(s)$ and $\overline{H}_{\mathrm{osc}, j}(s)$.

## Main declarations

- `Papers.«arxiv-2409.17242».DisorderedSpinChain.siteFieldUnitary_eq_sum`: spectral expansion
  $W_j(t) = \sum_a \exp(i h_j e_j^a t) \iota_j(P_j^a)$.
- `Papers.«arxiv-2409.17242».DisorderedSpinChain.transformedHamiltonian`,
  `Papers.«arxiv-2409.17242».DisorderedSpinChain.transformedWeight`: forward field-removed
  Hamiltonian $\overline{H}(s)$ and spread weight $f_x(k, s)$ with conventional integral bound.
- `Papers.«arxiv-2409.17242».DisorderedSpinChain.fixedHamiltonian`,
  `Papers.«arxiv-2409.17242».DisorderedSpinChain.oscHamiltonian`,
  `Papers.«arxiv-2409.17242».DisorderedSpinChain.blockTerm`: decomposition
  $\overline{H}(s) = \overline{H}_{\mathrm{fix}, j}(s) + \overline{H}_{\mathrm{osc}, j}(s)$
  and projected block operators $\overline{H}_B^{ac}(s)$.
- `Papers.«arxiv-2409.17242».DisorderedSpinChain.norm_blockTerm_le`,
  `Papers.«arxiv-2409.17242».DisorderedSpinChain.norm_oscHamiltonian_le`,
  `Papers.«arxiv-2409.17242».DisorderedSpinChain.hasDerivAt_blockTerm`,
  `Papers.«arxiv-2409.17242».DisorderedSpinChain.norm_blockTermDeriv_le`: Eqs. (30)–(33) bounds.

## Source correspondence

- `main.tex` (`arXiv:2409.17242v1`, Sec. III.A):
  - Eqs. (27)–(33): `transformedHamiltonian_eq_fixed_add_osc`, `norm_oscHamiltonian_le`,
    `norm_blockTerm_le`, `hasDerivAt_blockTerm`, `norm_blockTermDeriv_le`,
    `liouvillian_oscHamiltonian_eq_sum`.
-/

public section

open scoped BigOperators InnerProductSpace
open PaperLib.QuantumInformation

namespace Papers.arxiv_2409_17242

section ListHelpers

private lemma list_filter_pair_eq {N : ℕ} (j₁ j₂ : Fin N) (hj : j₁ < j₂) :
    (List.finRange N).filter (fun x ↦ decide (x ∈ ({j₁, j₂} : Finset (Fin N)))) = [j₁, j₂] := by
  have hnd : ((List.finRange N).filter
      (fun x ↦ decide (x ∈ ({j₁, j₂} : Finset (Fin N))))).Nodup :=
    (List.nodup_finRange N).filter _
  have hpair : ((List.finRange N).filter
      (fun x ↦ decide (x ∈ ({j₁, j₂} : Finset (Fin N))))).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange N).filter _
  have hmem : ∀ x : Fin N, x ∈ (List.finRange N).filter
      (fun y ↦ decide (y ∈ ({j₁, j₂} : Finset (Fin N)))) ↔ x = j₁ ∨ x = j₂ := by
    intro x
    simp [List.mem_filter, List.mem_finRange]
  set L := (List.finRange N).filter (fun y ↦ decide (y ∈ ({j₁, j₂} : Finset (Fin N))))
  have hlen : L.length = 2 := by
    have hcard : L.toFinset.card = 2 := by
      have hset : L.toFinset = {j₁, j₂} := by
        ext x
        rw [List.mem_toFinset, hmem x, Finset.mem_insert, Finset.mem_singleton]
      rw [hset, Finset.card_pair hj.ne]
    rwa [List.toFinset_card_of_nodup hnd] at hcard
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, L'⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · have hab : a < b := by simpa using hpair
    have ha : a = j₁ ∨ a = j₂ := (hmem a).1 List.mem_cons_self
    have hb : b = j₁ ∨ b = j₂ := (hmem b).1 (List.mem_cons_of_mem a List.mem_cons_self)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact False.elim (lt_irrefl _ hab)
    · rfl
    · exact False.elim (lt_asymm hj hab)
    · exact False.elim (lt_irrefl _ hab)
  · simp at hlen

private lemma list_prod_two_site_unitary {N d : ℕ} (U : Fin N → SpinChainOp N d)
    (hcomm : ∀ a c, a ≠ c → U a * U c = U c * U a) {j₁ j₂ : Fin N} (hj : j₁ < j₂) :
    (((List.finRange N).filter (fun x ↦ decide (x ∈ ({j₁, j₂} : Finset (Fin N))))).map U).prod =
      U j₂ * U j₁ := by
  rw [list_filter_pair_eq j₁ j₂ hj]
  simp [hcomm j₁ j₂ hj.ne]

end ListHelpers

namespace DisorderedSpinChain

section FieldUnitary

/-- Spectral expansion of the single-site field-removal unitary
$W_j(t) = \sum_a \exp(i h_j e_j^a t) \iota_j(P_j^a)$. -/
theorem siteFieldUnitary_eq_sum {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N) (t : ℝ) :
    C.toNearestNeighborChain.siteFieldUnitary j t =
      ∑ a : Fin d,
        Complex.exp (Complex.I * ((C.field j * localEigval (C.hlocal_sa j) a : ℝ) : ℂ) *
          (t : ℂ)) • C.siteProj j a := by
  let U : ℝ → SpinChainOp N d := fun s ↦
    ∑ a : Fin d,
      Complex.exp (Complex.I * ((C.field j * localEigval (C.hlocal_sa j) a : ℝ) : ℂ) *
        (s : ℂ)) • C.siteProj j a
  let A : SpinChainOp N d :=
    (Complex.I * (C.field j : ℂ)) • embedSiteOp j (C.localOp j)
  have hU0 : U 0 = 1 := by
    simp [U]
  have hUderiv : ∀ s, HasDerivAt U (A * U s) s := by
    intro s
    have hterm : ∀ a : Fin d,
        HasDerivAt
          (fun r : ℝ ↦
            Complex.exp (Complex.I * ((C.field j * localEigval (C.hlocal_sa j) a : ℝ) : ℂ) *
              (r : ℂ)) • C.siteProj j a)
          ((Complex.I * ((C.field j * localEigval (C.hlocal_sa j) a : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((C.field j * localEigval (C.hlocal_sa j) a : ℝ) : ℂ) *
              (s : ℂ))) • C.siteProj j a) s := by
      intro a
      set ω : ℂ := Complex.I * ((C.field j * localEigval (C.hlocal_sa j) a : ℝ) : ℂ)
      have hlin : HasDerivAt (fun r : ℝ ↦ ω * (r : ℂ)) ω s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul ω
      have hexp : HasDerivAt (fun r : ℝ ↦ Complex.exp (ω * (r : ℂ)))
          (Complex.exp (ω * (s : ℂ)) * ω) s :=
        hlin.cexp
      refine (hexp.smul_const (C.siteProj j a)).congr_deriv ?_
      rw [mul_comm]
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun a _ ↦ hterm a
    refine hsum.congr_deriv ?_
    simp only [U, A, Finset.mul_sum, mul_smul_comm, smul_mul_assoc]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [C.embed_localOp_mul_siteProj j a, smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  have heq := TauCeti.eq_dysonSeriesLeft_mul (continuous_const (y := A)) hUderiv t
  rw [hU0, mul_one] at heq
  rw [NearestNeighborChain.siteFieldUnitary_def, toNearestNeighborChain_field,
    toNearestNeighborChain_localOp]
  exact heq.symm

/-- Adjoint spectral expansion of the single-site field-removal unitary
$W_j(t)^\dagger = \sum_a \exp(-i h_j e_j^a t) \iota_j(P_j^a)$. -/
lemma siteFieldUnitary_adjoint_eq_sum {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (t : ℝ) :
    (C.toNearestNeighborChain.siteFieldUnitary j t).adjoint =
      ∑ a : Fin d,
        Complex.exp (-Complex.I * ((C.field j * localEigval (C.hlocal_sa j) a : ℝ) : ℂ) *
          (t : ℂ)) • C.siteProj j a := by
  rw [C.siteFieldUnitary_eq_sum j t, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [adjoint_smul_op, C.siteProj_adjoint, ← Complex.exp_conj]
  congr 2
  simp [Complex.conj_ofReal]

end FieldUnitary

section TransformedDynamics

/-- Forward field-removed Hamiltonian
$\overline{H}(s) := \sum_{m=0}^{N-2} W(s) H_{m,m+1}(s) W(s)^\dagger$. -/
noncomputable def transformedHamiltonian {N d : ℕ} (C : DisorderedSpinChain N d) (s : ℝ) :
    SpinChainOp N d :=
  ∑ m : Fin (N - 1), C.toNearestNeighborChain.transformedBond m s s

/-- Definitional expansion of `transformedHamiltonian`. -/
lemma transformedHamiltonian_def {N d : ℕ} (C : DisorderedSpinChain N d) (s : ℝ) :
    C.transformedHamiltonian s =
      ∑ m : Fin (N - 1), C.toNearestNeighborChain.transformedBond m s s := by
  rfl

private lemma continuous_sum_op {N d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → SpinChainOp N d) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous (fun _ : ℝ ↦ (0 : SpinChainOp N d)))
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact continuous_add_op (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `C.transformedHamiltonian`. -/
lemma continuous_transformedHamiltonian {N d : ℕ} (C : DisorderedSpinChain N d) :
    Continuous C.transformedHamiltonian := by
  rw [show C.transformedHamiltonian =
      fun s ↦ ∑ m : Fin (N - 1), C.toNearestNeighborChain.transformedBond m s s from
      funext C.transformedHamiltonian_def]
  refine continuous_sum_op Finset.univ _ fun m _ ↦ ?_
  have hW := C.toNearestNeighborChain.continuous_fieldRemovalUnitary
  have hb := C.toNearestNeighborChain.hbond_cont m
  simp_rw [NearestNeighborChain.transformedBond_def]
  exact (hW.mul hb).mul (continuous_adjoint_op hW)

/-- Self-adjointness of `C.transformedHamiltonian s`. -/
lemma adjoint_transformedHamiltonian {N d : ℕ} (C : DisorderedSpinChain N d) (s : ℝ) :
    (C.transformedHamiltonian s).adjoint = C.transformedHamiltonian s := by
  simp only [transformedHamiltonian_def, map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ C.toNearestNeighborChain.adjoint_transformedBond m s s

/-- Field-removed Hamiltonian of the horizon-$T$ reversed chain equals
`C.toNearestNeighborChain.transformedRevHamiltonian T s`. -/
lemma transformedHamiltonian_reverse_eq {N d : ℕ} (C : DisorderedSpinChain N d) (T s : ℝ) :
    (C.reverse T).transformedHamiltonian s =
      C.toNearestNeighborChain.transformedRevHamiltonian T s := by
  rw [transformedHamiltonian_def, NearestNeighborChain.transformedRevHamiltonian_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  refine NearestNeighborChain.transformedBond_congr ?_ ?_ ?_
  · rw [toNearestNeighborChain_localOp, toNearestNeighborChain_localOp, reverse_localOp]
  · rw [toNearestNeighborChain_field, toNearestNeighborChain_field, reverse_field]
  · rw [toNearestNeighborChain_bond, toNearestNeighborChain_bond, reverse_bond]

/-- Backward Schrödinger propagator identity for `C.transformedHamiltonian`. -/
lemma backwardSchrodingerProp_transformedHamiltonian {N d : ℕ} (C : DisorderedSpinChain N d)
    (s : ℝ) :
    backwardSchrodingerProp C.transformedHamiltonian s =
      C.toNearestNeighborChain.fieldRemovalUnitary s *
        backwardSchrodingerProp C.toNearestNeighborChain.hamiltonian s := by
  let D := C.reverse 0
  have hloc : D.toNearestNeighborChain.localOp = C.toNearestNeighborChain.localOp := by
    rw [toNearestNeighborChain_localOp, toNearestNeighborChain_localOp, reverse_localOp]
  have hfld : D.toNearestNeighborChain.field = C.toNearestNeighborChain.field := by
    rw [toNearestNeighborChain_field, toNearestNeighborChain_field, reverse_field]
  have h1 : D.toNearestNeighborChain.transformedRevHamiltonian 0 = C.transformedHamiltonian := by
    funext u
    rw [NearestNeighborChain.transformedRevHamiltonian_def, transformedHamiltonian_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    refine NearestNeighborChain.transformedBond_congr hloc hfld ?_
    rw [toNearestNeighborChain_bond, toNearestNeighborChain_bond, reverse_bond]
    congr 1
    ring
  have h2 : (fun u ↦ D.toNearestNeighborChain.hamiltonian (0 - u)) =
      C.toNearestNeighborChain.hamiltonian := by
    funext u
    refine NearestNeighborChain.hamiltonian_congr hloc hfld fun m ↦ ?_
    rw [toNearestNeighborChain_bond, toNearestNeighborChain_bond, reverse_bond, sub_sub_cancel]
  have hW : D.toNearestNeighborChain.fieldRemovalUnitary s =
      C.toNearestNeighborChain.fieldRemovalUnitary s :=
    NearestNeighborChain.fieldRemovalUnitary_congr hloc hfld s
  have hV := D.toNearestNeighborChain.backwardSchrodingerProp_transformedRev 0 s
  rw [h1, h2, hW] at hV
  exact hV

/-- Superoperator evolution under $\overline{H}$ equals conjugation by $W(s)$ of superoperator
evolution under $H$. -/
theorem superProp_transformedHamiltonian_eq {N d : ℕ} (C : DisorderedSpinChain N d)
    (s : ℝ) (B : SpinChainOp N d) :
    superProp C.transformedHamiltonian s 0 B =
      C.toNearestNeighborChain.fieldRemovalUnitary s *
        superProp C.toNearestNeighborChain.hamiltonian s 0 B *
        (C.toNearestNeighborChain.fieldRemovalUnitary s).adjoint := by
  have hone : (1 : SpinChainOp N d).adjoint = 1 := ContinuousLinearMap.adjoint_id
  rw [superProp_def, superProp_def]
  simp_rw [backwardSchrodingerProp_zero, hone, mul_one,
    C.backwardSchrodingerProp_transformedHamiltonian s, adjoint_mul_op]
  simp only [mul_assoc]

/-- Spread weight of `superProp C.transformedHamiltonian s 0 A` past site $k$. -/
noncomputable def transformedWeight {N d : ℕ} (C : DisorderedSpinChain N d)
    (A : SpinChainOp N d) (k : ℤ) (s : ℝ) : ℝ :=
  ‖projSuperop (geSites N k) (superProp C.transformedHamiltonian s 0 A)‖

/-- Definitional expansion of `transformedWeight`. -/
lemma transformedWeight_def {N d : ℕ} (C : DisorderedSpinChain N d)
    (A : SpinChainOp N d) (k : ℤ) (s : ℝ) :
    C.transformedWeight A k s =
      ‖projSuperop (geSites N k) (superProp C.transformedHamiltonian s 0 A)‖ := by
  rfl

/-- Nonnegativity of `transformedWeight`. -/
lemma transformedWeight_nonneg {N d : ℕ} (C : DisorderedSpinChain N d)
    (A : SpinChainOp N d) (k : ℤ) (s : ℝ) :
    0 ≤ C.transformedWeight A k s := by
  rw [transformedWeight_def]
  exact norm_nonneg _

/-- Continuity of `s ↦ C.transformedWeight A k s`. -/
lemma continuous_transformedWeight {N d : ℕ} (C : DisorderedSpinChain N d)
    (A : SpinChainOp N d) (k : ℤ) :
    Continuous (C.transformedWeight A k) := by
  rw [show C.transformedWeight A k = fun s ↦
      ‖projSuperop (geSites N k) (superProp C.transformedHamiltonian s 0 A)‖ from
      funext (C.transformedWeight_def A k)]
  exact (projCLM (geSites N k)).continuous.comp
    (continuous_superProp_left C.continuous_transformedHamiltonian 0 A) |>.norm

/-- Reversed transformed spread weight equals `lrRevWeight` of the original chain. -/
lemma transformedWeight_reverse_eq_lrRevWeight {N d : ℕ} (C : DisorderedSpinChain N d)
    (T : ℝ) (A : SpinChainOp N d) (k : ℤ) (s : ℝ) :
    (C.reverse T).transformedWeight A k s =
      lrRevWeight C.toNearestNeighborChain.hamiltonian T A k s := by
  have hH : (C.reverse T).transformedHamiltonian =
      C.toNearestNeighborChain.transformedRevHamiltonian T :=
    funext (C.transformedHamiltonian_reverse_eq T)
  rw [transformedWeight_def, hH, ← C.toNearestNeighborChain.lrRevWeight_eq_transformed T A k s]

/-- At final time $s = T$, the reversed transformed weight equals the Heisenberg spread weight
`lrWeight` of the original chain. -/
lemma transformedWeight_reverse_eq_lrWeight {N d : ℕ} (C : DisorderedSpinChain N d)
    (T : ℝ) (A : SpinChainOp N d) (k : ℤ) :
    (C.reverse T).transformedWeight A k T =
      lrWeight C.toNearestNeighborChain.hamiltonian A k T := by
  rw [transformedWeight_reverse_eq_lrRevWeight,
    ← lrWeight_eq_lrRevWeight C.toNearestNeighborChain.continuous_hamiltonian
      C.toNearestNeighborChain.adjoint_hamiltonian T A k]

/-- Global norm bound `C.transformedWeight A k s ≤ 2 * ‖A‖`. -/
lemma transformedWeight_le {N d : ℕ} (C : DisorderedSpinChain N d)
    (A : SpinChainOp N d) (k : ℤ) (s : ℝ) :
    C.transformedWeight A k s ≤ 2 * ‖A‖ := by
  rw [transformedWeight_def]
  calc ‖projSuperop (geSites N k) (superProp C.transformedHamiltonian s 0 A)‖
      ≤ 2 * ‖superProp C.transformedHamiltonian s 0 A‖ := norm_projSuperop_le _ _
    _ = 2 * ‖A‖ := by
        rw [norm_superProp C.continuous_transformedHamiltonian
          C.adjoint_transformedHamiltonian s 0 A]

/-- Monotonicity factor-2 bound `C.transformedWeight A k₂ s ≤ 2 * C.transformedWeight A k₁ s`
when $k_1 \le k_2$. -/
lemma transformedWeight_le_two_mul_of_le {N d : ℕ} (C : DisorderedSpinChain N d)
    (A : SpinChainOp N d) {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) (s : ℝ) :
    C.transformedWeight A k₂ s ≤ 2 * C.transformedWeight A k₁ s := by
  rw [transformedWeight_def, transformedWeight_def,
    ← projSuperop_projSuperop_of_subset (geSites_mono hk)]
  exact norm_projSuperop_le _ _

/-- Conventional Lieb–Robinson integral step for `C.transformedWeight`. -/
lemma transformedWeight_succ_le_integral {N d : ℕ} (C : DisorderedSpinChain N d)
    {x j : Fin N} {A_x : SpinChainOp N d} (hAx : IsSupportedOn ({x} : Finset (Fin N)) A_x)
    {k : ℤ} (hkj : k ≤ (j : ℤ)) (hxj : x ≤ j) (hjN : j.1 + 1 < N) {s : ℝ} (hs : 0 ≤ s) :
    C.transformedWeight A_x ((j : ℤ) + 1) s ≤
      4 * C.J * ∫ u in 0..s, C.transformedWeight A_x k u := by
  let D := C.reverse 0
  have hloc : (D.reverse 0).toNearestNeighborChain.localOp = C.toNearestNeighborChain.localOp := by
    rw [toNearestNeighborChain_localOp, toNearestNeighborChain_localOp, reverse_localOp,
      reverse_localOp]
  have hfld : (D.reverse 0).toNearestNeighborChain.field = C.toNearestNeighborChain.field := by
    rw [toNearestNeighborChain_field, toNearestNeighborChain_field, reverse_field, reverse_field]
  have hrev_rev : ∀ m u, (D.reverse 0).transformedWeight A_x m u = C.transformedWeight A_x m u := by
    intro m u
    have hH : (D.reverse 0).transformedHamiltonian = C.transformedHamiltonian := by
      funext r
      rw [transformedHamiltonian_def, transformedHamiltonian_def]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      refine NearestNeighborChain.transformedBond_congr hloc hfld ?_
      rw [toNearestNeighborChain_bond, toNearestNeighborChain_bond, reverse_bond, reverse_bond,
        zero_sub, zero_sub, neg_neg]
    simp only [transformedWeight_def, hH]
  rw [← hrev_rev ((j : ℤ) + 1) s, transformedWeight_reverse_eq_lrRevWeight]
  have hstep := D.toNearestNeighborChain.lrRevWeight_succ_le_integral 0 hAx hkj hxj hjN hs
  rw [toNearestNeighborChain_J, reverse_J] at hstep
  refine hstep.trans_eq ?_
  congr 1
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [← transformedWeight_reverse_eq_lrRevWeight, hrev_rev k u]

end TransformedDynamics

section BlockDecomposition

/-- Left dressed bond operator
$\overline{H}_{j-1,j}(s) := W_{j-1}(s) H_{j-1,j}(s) W_{j-1}(s)^\dagger$ without the $h_j$ factor.
-/
noncomputable def leftDressedBond {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (s : ℝ) : SpinChainOp N d :=
  C.toNearestNeighborChain.siteFieldUnitary ⟨j.1 - 1, by omega⟩ s *
    C.bond ⟨j.1 - 1, by omega⟩ s *
    (C.toNearestNeighborChain.siteFieldUnitary ⟨j.1 - 1, by omega⟩ s).adjoint

/-- Definitional expansion of `leftDressedBond`. -/
lemma leftDressedBond_def {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (s : ℝ) :
    C.leftDressedBond j hj0 s =
      C.toNearestNeighborChain.siteFieldUnitary ⟨j.1 - 1, by omega⟩ s *
        C.bond ⟨j.1 - 1, by omega⟩ s *
        (C.toNearestNeighborChain.siteFieldUnitary ⟨j.1 - 1, by omega⟩ s).adjoint := by
  rfl

/-- Right dressed bond operator
$\overline{H}_{j,j+1}(s) := W_{j+1}(s) H_{j,j+1}(s) W_{j+1}(s)^\dagger$ without the $h_j$ factor.
-/
noncomputable def rightDressedBond {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hjN : j.1 + 1 < N) (s : ℝ) : SpinChainOp N d :=
  C.toNearestNeighborChain.siteFieldUnitary ⟨j.1 + 1, hjN⟩ s *
    C.bond ⟨j.1, by omega⟩ s *
    (C.toNearestNeighborChain.siteFieldUnitary ⟨j.1 + 1, hjN⟩ s).adjoint

/-- Definitional expansion of `rightDressedBond`. -/
lemma rightDressedBond_def {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hjN : j.1 + 1 < N) (s : ℝ) :
    C.rightDressedBond j hjN s =
      C.toNearestNeighborChain.siteFieldUnitary ⟨j.1 + 1, hjN⟩ s *
        C.bond ⟨j.1, by omega⟩ s *
        (C.toNearestNeighborChain.siteFieldUnitary ⟨j.1 + 1, hjN⟩ s).adjoint := by
  rfl

/-- Sum $\overline{H}_{j-1,j}(s) + \overline{H}_{j,j+1}(s)$ of the two dressed bonds adjacent to
site $j$. -/
noncomputable def localCouplingOp {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (s : ℝ) : SpinChainOp N d :=
  C.leftDressedBond j hj0 s + C.rightDressedBond j hjN s

/-- Definitional expansion of `localCouplingOp`. -/
lemma localCouplingOp_def {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (s : ℝ) :
    C.localCouplingOp j hj0 hjN s = C.leftDressedBond j hj0 s + C.rightDressedBond j hjN s := by
  rfl

/-- Projected block interaction operator
$\overline{H}_B^{ac}(s) :=
\iota_j(P_j^a)\bigl(\overline{H}_{j-1,j}(s) + \overline{H}_{j,j+1}(s)\bigr)\iota_j(P_j^c)$. -/
noncomputable def blockTerm {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (a c : Fin d) (s : ℝ) : SpinChainOp N d :=
  C.siteProj j a * C.localCouplingOp j hj0 hjN s * C.siteProj j c

/-- Definitional expansion of `blockTerm`. -/
lemma blockTerm_def {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (a c : Fin d) (s : ℝ) :
    C.blockTerm j hj0 hjN a c s =
      C.siteProj j a * C.localCouplingOp j hj0 hjN s * C.siteProj j c := by
  rfl

/-- All bonds strictly to the left of site $j$, conjugated by $W(s)$. -/
noncomputable def leftOuterHamiltonian {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (s : ℝ) : SpinChainOp N d :=
  ∑ m ∈ Finset.univ.filter (fun m : Fin (N - 1) ↦ m.1 + 1 < j.1),
    C.toNearestNeighborChain.transformedBond m s s

/-- All bonds strictly to the right of site $j$, conjugated by $W(s)$. -/
noncomputable def rightOuterHamiltonian {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (s : ℝ) : SpinChainOp N d :=
  ∑ m ∈ Finset.univ.filter (fun m : Fin (N - 1) ↦ j.1 < m.1),
    C.toNearestNeighborChain.transformedBond m s s

/-- All bonds strictly avoiding site $j$, conjugated by $W(s)$. -/
noncomputable def outerBondsHamiltonian {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (s : ℝ) : SpinChainOp N d :=
  ∑ m ∈ Finset.univ.filter (fun m : Fin (N - 1) ↦ m.1 + 1 ≠ j.1 ∧ m.1 ≠ j.1),
    C.toNearestNeighborChain.transformedBond m s s

/-- Decomposition of `outerBondsHamiltonian` into left (`m + 1 < j`) and right (`j < m`)
outer Hamiltonians. -/
lemma outerBondsHamiltonian_eq_add {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N) (s : ℝ) :
    C.outerBondsHamiltonian j s =
      C.leftOuterHamiltonian j s + C.rightOuterHamiltonian j s := by
  rw [outerBondsHamiltonian, leftOuterHamiltonian, rightOuterHamiltonian]
  have hunion : Finset.univ.filter (fun m : Fin (N - 1) ↦ m.1 + 1 ≠ j.1 ∧ m.1 ≠ j.1) =
      Finset.univ.filter (fun m : Fin (N - 1) ↦ m.1 + 1 < j.1) ∪
      Finset.univ.filter (fun m : Fin (N - 1) ↦ j.1 < m.1) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_union, true_and]
    omega
  have hdisj : Disjoint
      (Finset.univ.filter (fun m : Fin (N - 1) ↦ m.1 + 1 < j.1))
      (Finset.univ.filter (fun m : Fin (N - 1) ↦ j.1 < m.1)) := by
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
    omega
  rw [hunion, Finset.sum_union hdisj]

/-- Spin-$j$-diagonal part $\overline{H}_{\mathrm{fix}, j}(s)$ of $\overline{H}(s)$. -/
noncomputable def fixedHamiltonian {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (s : ℝ) : SpinChainOp N d :=
  C.outerBondsHamiltonian j s + ∑ a : Fin d, C.blockTerm j hj0 hjN a a s

/-- Definitional expansion of `fixedHamiltonian`. -/
lemma fixedHamiltonian_def {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (s : ℝ) :
    C.fixedHamiltonian j hj0 hjN s =
      C.outerBondsHamiltonian j s + ∑ a : Fin d, C.blockTerm j hj0 hjN a a s := by
  rfl

/-- Diagonal projection of the left dressed bond onto eigenspace $a$ of $\hat{s}_j$:
$\iota_j(P_j^a) \overline{H}_{j-1,j}(s) \iota_j(P_j^a)$. -/
noncomputable def leftBlockDiag {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (a : Fin d) (s : ℝ) : SpinChainOp N d :=
  C.siteProj j a * C.leftDressedBond j hj0 s * C.siteProj j a

/-- Diagonal projection of the right dressed bond onto eigenspace $a$ of $\hat{s}_j$:
$\iota_j(P_j^a) \overline{H}_{j,j+1}(s) \iota_j(P_j^a)$. -/
noncomputable def rightBlockDiag {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hjN : j.1 + 1 < N) (a : Fin d) (s : ℝ) : SpinChainOp N d :=
  C.siteProj j a * C.rightDressedBond j hjN s * C.siteProj j a

/-- Definitional expansion of `leftBlockDiag`. -/
lemma leftBlockDiag_def {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (a : Fin d) (s : ℝ) :
    C.leftBlockDiag j hj0 a s =
      C.siteProj j a * C.leftDressedBond j hj0 s * C.siteProj j a := by
  rfl

/-- Definitional expansion of `rightBlockDiag`. -/
lemma rightBlockDiag_def {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hjN : j.1 + 1 < N) (a : Fin d) (s : ℝ) :
    C.rightBlockDiag j hjN a s =
      C.siteProj j a * C.rightDressedBond j hjN s * C.siteProj j a := by
  rfl

/-- Compact split of `C.fixedHamiltonian j hj0 hjN s` into left/right outer bonds and diagonal
projected adjacent bonds. -/
lemma fixedHamiltonian_eq_split {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (s : ℝ) :
    C.fixedHamiltonian j hj0 hjN s =
      C.leftOuterHamiltonian j s + C.rightOuterHamiltonian j s +
        ∑ a : Fin d, (C.leftBlockDiag j hj0 a s + C.rightBlockDiag j hjN a s) := by
  rw [fixedHamiltonian_def, outerBondsHamiltonian_eq_add]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [blockTerm_def, localCouplingOp_def, leftBlockDiag_def, rightBlockDiag_def, mul_add, add_mul]

/-- Rapidly oscillating off-diagonal part $\overline{H}_{\mathrm{osc}, j}(s)$ of $\overline{H}(s)$.
-/
noncomputable def oscHamiltonian {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (s : ℝ) : SpinChainOp N d :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 ≠ p.2),
    Complex.exp (Complex.I *
      ((C.field j * (localEigval (C.hlocal_sa j) p.1 - localEigval (C.hlocal_sa j) p.2) : ℝ) : ℂ) *
      (s : ℂ)) • C.blockTerm j hj0 hjN p.1 p.2 s

/-- Definitional expansion of `oscHamiltonian`. -/
lemma oscHamiltonian_def {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (s : ℝ) :
    C.oscHamiltonian j hj0 hjN s =
      ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 ≠ p.2),
        Complex.exp (Complex.I *
          ((C.field j * (localEigval (C.hlocal_sa j) p.1 -
            localEigval (C.hlocal_sa j) p.2) : ℝ) : ℂ) *
          (s : ℂ)) • C.blockTerm j hj0 hjN p.1 p.2 s := by
  rfl

private lemma transformedBond_left_eq {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (s : ℝ) :
    C.toNearestNeighborChain.transformedBond ⟨j.1 - 1, by omega⟩ s s =
      C.toNearestNeighborChain.siteFieldUnitary j s *
        C.leftDressedBond j hj0 s *
        (C.toNearestNeighborChain.siteFieldUnitary j s).adjoint := by
  let jPrev : Fin N := ⟨j.1 - 1, by omega⟩
  have hjlt : jPrev < j := Fin.mk_lt_mk.2 (by omega)
  have hsupp : IsSupportedOn ({jPrev, j} : Finset (Fin N)) (C.bond ⟨j.1 - 1, by omega⟩ s) := by
    convert C.hbond_supp ⟨j.1 - 1, by omega⟩ s using 2
    ext i
    simp only [Finset.mem_singleton, Fin.ext_iff]
    omega
  have hfilt := NearestNeighborChain.list_site_unitary_conj_eq_filter {jPrev, j}
    (fun k ↦ C.toNearestNeighborChain.siteFieldUnitary k s)
    (fun k ↦ C.toNearestNeighborChain.isSupportedOn_siteFieldUnitary k s)
    (fun k ↦ C.toNearestNeighborChain.siteFieldUnitary_mul_adjoint_self k s)
    (List.finRange N) hsupp
  have hcomm : ∀ a c : Fin N, a ≠ c →
      C.toNearestNeighborChain.siteFieldUnitary a s *
        C.toNearestNeighborChain.siteFieldUnitary c s =
      C.toNearestNeighborChain.siteFieldUnitary c s *
        C.toNearestNeighborChain.siteFieldUnitary a s := fun a c hac ↦
    (C.toNearestNeighborChain.isSupportedOn_siteFieldUnitary a s).commute_of_disjoint
      (Finset.disjoint_singleton.2 hac)
      (C.toNearestNeighborChain.isSupportedOn_siteFieldUnitary c s)
  have hprod : (((List.finRange N).filter
      (fun x ↦ decide (x ∈ ({jPrev, j} : Finset (Fin N))))).map
      (fun k ↦ C.toNearestNeighborChain.siteFieldUnitary k s)).prod =
      C.toNearestNeighborChain.siteFieldUnitary j s *
        C.toNearestNeighborChain.siteFieldUnitary jPrev s :=
    list_prod_two_site_unitary (fun k ↦ C.toNearestNeighborChain.siteFieldUnitary k s) hcomm hjlt
  rw [NearestNeighborChain.transformedBond_def, NearestNeighborChain.fieldRemovalUnitary_def,
    toNearestNeighborChain_bond, hfilt, hprod, adjoint_mul_op]
  simp only [leftDressedBond_def, jPrev, mul_assoc]

private lemma transformedBond_right_eq {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hjN : j.1 + 1 < N) (s : ℝ) :
    C.toNearestNeighborChain.transformedBond ⟨j.1, by omega⟩ s s =
      C.toNearestNeighborChain.siteFieldUnitary j s *
        C.rightDressedBond j hjN s *
        (C.toNearestNeighborChain.siteFieldUnitary j s).adjoint := by
  let jNext : Fin N := ⟨j.1 + 1, hjN⟩
  have hjlt : j < jNext := Fin.mk_lt_mk.2 (by omega)
  have hsupp : IsSupportedOn ({j, jNext} : Finset (Fin N)) (C.bond ⟨j.1, by omega⟩ s) :=
    C.hbond_supp ⟨j.1, by omega⟩ s
  have hfilt := NearestNeighborChain.list_site_unitary_conj_eq_filter {j, jNext}
    (fun k ↦ C.toNearestNeighborChain.siteFieldUnitary k s)
    (fun k ↦ C.toNearestNeighborChain.isSupportedOn_siteFieldUnitary k s)
    (fun k ↦ C.toNearestNeighborChain.siteFieldUnitary_mul_adjoint_self k s)
    (List.finRange N) hsupp
  have hcomm : ∀ a c : Fin N, a ≠ c →
      C.toNearestNeighborChain.siteFieldUnitary a s *
        C.toNearestNeighborChain.siteFieldUnitary c s =
      C.toNearestNeighborChain.siteFieldUnitary c s *
        C.toNearestNeighborChain.siteFieldUnitary a s := fun a c hac ↦
    (C.toNearestNeighborChain.isSupportedOn_siteFieldUnitary a s).commute_of_disjoint
      (Finset.disjoint_singleton.2 hac)
      (C.toNearestNeighborChain.isSupportedOn_siteFieldUnitary c s)
  have hprod : (((List.finRange N).filter
      (fun x ↦ decide (x ∈ ({j, jNext} : Finset (Fin N))))).map
      (fun k ↦ C.toNearestNeighborChain.siteFieldUnitary k s)).prod =
      C.toNearestNeighborChain.siteFieldUnitary j s *
        C.toNearestNeighborChain.siteFieldUnitary jNext s := by
    rw [list_prod_two_site_unitary
      (fun k ↦ C.toNearestNeighborChain.siteFieldUnitary k s) hcomm hjlt]
    exact hcomm jNext j hjlt.ne'
  rw [NearestNeighborChain.transformedBond_def, NearestNeighborChain.fieldRemovalUnitary_def,
    toNearestNeighborChain_bond, hfilt, hprod, adjoint_mul_op]
  simp only [rightDressedBond_def, jNext, mul_assoc]

/-- Exact spectral decomposition of the transformed Hamiltonian around site $j$:
$\overline{H}(s) = \overline{H}_{\mathrm{fix}, j}(s) + \overline{H}_{\mathrm{osc}, j}(s)$. -/
theorem transformedHamiltonian_eq_fixed_add_osc {N d : ℕ} (C : DisorderedSpinChain N d)
    (j : Fin N) (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (s : ℝ) :
    C.transformedHamiltonian s =
      C.fixedHamiltonian j hj0 hjN s + C.oscHamiltonian j hj0 hjN s := by
  let mL : Fin (N - 1) := ⟨j.1 - 1, by omega⟩
  let mR : Fin (N - 1) := ⟨j.1, by omega⟩
  have hmLR : mL ≠ mR := by
    intro h
    have := congr_arg Fin.val h
    simp only [mL, mR] at this
    omega
  have hmL_not : mL ∉ Finset.univ.filter
      (fun m : Fin (N - 1) ↦ m.1 + 1 ≠ j.1 ∧ m.1 ≠ j.1) := by
    simp [mL]; omega
  have hmR_not : mR ∉ Finset.univ.filter
      (fun m : Fin (N - 1) ↦ m.1 + 1 ≠ j.1 ∧ m.1 ≠ j.1) := by
    simp [mR]
  have huniv : Finset.univ =
      insert mL (insert mR (Finset.univ.filter
        (fun m : Fin (N - 1) ↦ m.1 + 1 ≠ j.1 ∧ m.1 ≠ j.1))) := by
    ext m
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff, mL,
      mR, true_iff]
    omega
  have hmL_not2 : mL ∉ insert mR (Finset.univ.filter
      (fun m : Fin (N - 1) ↦ m.1 + 1 ≠ j.1 ∧ m.1 ≠ j.1)) := by
    simp [hmLR, hmL_not]
  have hbond_split : C.transformedHamiltonian s =
      C.outerBondsHamiltonian j s +
        C.toNearestNeighborChain.siteFieldUnitary j s *
          C.localCouplingOp j hj0 hjN s *
          (C.toNearestNeighborChain.siteFieldUnitary j s).adjoint := by
    rw [transformedHamiltonian_def, huniv, Finset.sum_insert hmL_not2, Finset.sum_insert hmR_not]
    rw [← outerBondsHamiltonian, transformedBond_left_eq C j hj0 s,
      transformedBond_right_eq C j hjN s, localCouplingOp_def]
    simp only [mul_add, add_mul]
    abel
  have hconj_expand :
      C.toNearestNeighborChain.siteFieldUnitary j s *
        C.localCouplingOp j hj0 hjN s *
        (C.toNearestNeighborChain.siteFieldUnitary j s).adjoint =
      ∑ p : Fin d × Fin d,
        Complex.exp (Complex.I *
          ((C.field j * (localEigval (C.hlocal_sa j) p.1 -
            localEigval (C.hlocal_sa j) p.2) : ℝ) : ℂ) *
          (s : ℂ)) • C.blockTerm j hj0 hjN p.1 p.2 s := by
    rw [C.siteFieldUnitary_adjoint_eq_sum j s, C.siteFieldUnitary_eq_sum j s,
      Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    congr 1
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hdiag : (∑ a : Fin d, C.blockTerm j hj0 hjN a a s) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 = p.2),
        Complex.exp (Complex.I *
          ((C.field j * (localEigval (C.hlocal_sa j) p.1 -
            localEigval (C.hlocal_sa j) p.2) : ℝ) : ℂ) *
          (s : ℂ)) • C.blockTerm j hj0 hjN p.1 p.2 s := by
    refine Finset.sum_bij' (fun a _ ↦ (a, a)) (fun p _ ↦ p.1)
      (fun a _ ↦ by simp) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ rfl) (fun p hp ↦ Prod.ext rfl (Finset.mem_filter.1 hp).2) ?_
    intro a _
    simp
  rw [hbond_split, hconj_expand, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : Fin d × Fin d ↦ p.1 = p.2), ← hdiag, ← oscHamiltonian_def,
    C.fixedHamiltonian_def j hj0 hjN s]
  abel

/-- Support of `leftDressedBond` on $\{j - 1, j\}$. -/
lemma isSupportedOn_leftDressedBond {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (s : ℝ) :
    IsSupportedOn ({⟨j.1 - 1, by omega⟩, j} : Finset (Fin N)) (C.leftDressedBond j hj0 s) := by
  let S : Finset (Fin N) := {⟨j.1 - 1, by omega⟩, j}
  have hW : IsSupportedOn S
      (C.toNearestNeighborChain.siteFieldUnitary ⟨j.1 - 1, by omega⟩ s) :=
    (C.toNearestNeighborChain.isSupportedOn_siteFieldUnitary ⟨j.1 - 1, by omega⟩ s).mono
      (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))
  have hB : IsSupportedOn S (C.bond ⟨j.1 - 1, by omega⟩ s) := by
    convert C.hbond_supp ⟨j.1 - 1, by omega⟩ s using 2
    ext i
    simp only [Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [leftDressedBond_def]
  exact (hW.mul hB).mul hW.adjoint

/-- Support of `rightDressedBond` on $\{j, j + 1\}$. -/
lemma isSupportedOn_rightDressedBond {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hjN : j.1 + 1 < N) (s : ℝ) :
    IsSupportedOn ({j, ⟨j.1 + 1, hjN⟩} : Finset (Fin N)) (C.rightDressedBond j hjN s) := by
  let S : Finset (Fin N) := {j, ⟨j.1 + 1, hjN⟩}
  have hW : IsSupportedOn S
      (C.toNearestNeighborChain.siteFieldUnitary ⟨j.1 + 1, hjN⟩ s) :=
    (C.toNearestNeighborChain.isSupportedOn_siteFieldUnitary ⟨j.1 + 1, hjN⟩ s).mono
      (Finset.singleton_subset_iff.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hB : IsSupportedOn S (C.bond ⟨j.1, by omega⟩ s) := C.hbond_supp ⟨j.1, by omega⟩ s
  rw [rightDressedBond_def]
  exact (hW.mul hB).mul hW.adjoint

/-- Support of `localCouplingOp` on the three-site block $\{j - 1, j, j + 1\}$. -/
lemma isSupportedOn_localCouplingOp {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (s : ℝ) :
    IsSupportedOn ({⟨j.1 - 1, by omega⟩, j, ⟨j.1 + 1, hjN⟩} : Finset (Fin N))
      (C.localCouplingOp j hj0 hjN s) := by
  let S : Finset (Fin N) := {⟨j.1 - 1, by omega⟩, j, ⟨j.1 + 1, hjN⟩}
  have hL : IsSupportedOn S (C.leftDressedBond j hj0 s) := by
    refine (C.isSupportedOn_leftDressedBond j hj0 s).mono ?_
    intro i hi
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    rcases hi with rfl | rfl <;> simp
  have hR : IsSupportedOn S (C.rightDressedBond j hjN s) := by
    refine (C.isSupportedOn_rightDressedBond j hjN s).mono ?_
    intro i hi
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    rcases hi with rfl | rfl <;> simp
  rw [localCouplingOp_def]
  exact hL.add hR

/-- Support of `blockTerm` on the three-site block $\{j - 1, j, j + 1\}$. -/
lemma isSupportedOn_blockTerm {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (a c : Fin d) (s : ℝ) :
    IsSupportedOn ({⟨j.1 - 1, by omega⟩, j, ⟨j.1 + 1, hjN⟩} : Finset (Fin N))
      (C.blockTerm j hj0 hjN a c s) := by
  let S : Finset (Fin N) := {⟨j.1 - 1, by omega⟩, j, ⟨j.1 + 1, hjN⟩}
  have ha : IsSupportedOn S (C.siteProj j a) :=
    (C.isSupportedOn_siteProj j a).mono
      (Finset.singleton_subset_iff.2 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have hc : IsSupportedOn S (C.siteProj j c) :=
    (C.isSupportedOn_siteProj j c).mono
      (Finset.singleton_subset_iff.2 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  rw [blockTerm_def]
  exact (ha.mul (C.isSupportedOn_localCouplingOp j hj0 hjN s)).mul hc

/-- Support of `leftBlockDiag` on $\{j - 1, j\}$. -/
lemma isSupportedOn_leftBlockDiag {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (a : Fin d) (s : ℝ) :
    IsSupportedOn ({⟨j.1 - 1, by omega⟩, j} : Finset (Fin N))
      (C.leftBlockDiag j hj0 a s) := by
  have ha : IsSupportedOn ({⟨j.1 - 1, by omega⟩, j} : Finset (Fin N)) (C.siteProj j a) :=
    (C.isSupportedOn_siteProj j a).mono
      (Finset.singleton_subset_iff.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  rw [leftBlockDiag_def]
  exact (ha.mul (C.isSupportedOn_leftDressedBond j hj0 s)).mul ha

/-- Support of `rightBlockDiag` on $\{j, j + 1\}$. -/
lemma isSupportedOn_rightBlockDiag {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hjN : j.1 + 1 < N) (a : Fin d) (s : ℝ) :
    IsSupportedOn ({j, ⟨j.1 + 1, hjN⟩} : Finset (Fin N)) (C.rightBlockDiag j hjN a s) := by
  have ha : IsSupportedOn ({j, ⟨j.1 + 1, hjN⟩} : Finset (Fin N)) (C.siteProj j a) :=
    (C.isSupportedOn_siteProj j a).mono (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))
  rw [rightBlockDiag_def]
  exact (ha.mul (C.isSupportedOn_rightDressedBond j hjN s)).mul ha

/-- Support of `leftOuterHamiltonian` on `ltSites N j` (sites strictly less than $j$). -/
lemma isSupportedOn_leftOuterHamiltonian {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (s : ℝ) :
    IsSupportedOn (ltSites N j) (C.leftOuterHamiltonian j s) := by
  rw [leftOuterHamiltonian]
  refine IsSupportedOn.finset_sum _ _ fun m hm ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
  refine (C.toNearestNeighborChain.isSupportedOn_transformedBond m s s).mono ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rw [mem_ltSites]
  rcases hi with rfl | rfl <;> dsimp only <;> omega

/-- Support of `rightOuterHamiltonian` on `geSites N (j + 1)` (sites strictly greater than $j$). -/
lemma isSupportedOn_rightOuterHamiltonian {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (s : ℝ) :
    IsSupportedOn (geSites N ((j : ℤ) + 1)) (C.rightOuterHamiltonian j s) := by
  rw [rightOuterHamiltonian]
  refine IsSupportedOn.finset_sum _ _ fun m hm ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
  refine (C.toNearestNeighborChain.isSupportedOn_transformedBond m s s).mono ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rw [mem_geSites]
  rcases hi with rfl | rfl <;> dsimp only <;> omega

/-- Support of `oscHamiltonian` on $\{j - 1, j, j + 1\}$. -/
lemma isSupportedOn_oscHamiltonian {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (s : ℝ) :
    IsSupportedOn ({⟨j.1 - 1, by omega⟩, j, ⟨j.1 + 1, hjN⟩} : Finset (Fin N))
      (C.oscHamiltonian j hj0 hjN s) := by
  rw [oscHamiltonian_def]
  refine IsSupportedOn.finset_sum _ _ fun p _ ↦ ?_
  exact (C.isSupportedOn_blockTerm j hj0 hjN p.1 p.2 s).smul _

/-- Operator-norm bound `‖C.leftDressedBond j hj0 s‖ ≤ C.J`. -/
lemma norm_leftDressedBond_le {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (s : ℝ) :
    ‖C.leftDressedBond j hj0 s‖ ≤ C.J := by
  rw [leftDressedBond_def, opNorm_unitary_conj
    (C.toNearestNeighborChain.siteFieldUnitary_adjoint_mul_self ⟨j.1 - 1, by omega⟩ s)
    (C.toNearestNeighborChain.siteFieldUnitary_mul_adjoint_self ⟨j.1 - 1, by omega⟩ s)]
  exact C.hbond_norm ⟨j.1 - 1, by omega⟩ s

/-- Operator-norm bound `‖C.rightDressedBond j hjN s‖ ≤ C.J`. -/
lemma norm_rightDressedBond_le {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hjN : j.1 + 1 < N) (s : ℝ) :
    ‖C.rightDressedBond j hjN s‖ ≤ C.J := by
  rw [rightDressedBond_def, opNorm_unitary_conj
    (C.toNearestNeighborChain.siteFieldUnitary_adjoint_mul_self ⟨j.1 + 1, hjN⟩ s)
    (C.toNearestNeighborChain.siteFieldUnitary_mul_adjoint_self ⟨j.1 + 1, hjN⟩ s)]
  exact C.hbond_norm ⟨j.1, by omega⟩ s

/-- Operator-norm bound `‖C.localCouplingOp j hj0 hjN s‖ ≤ 2 * C.J`. -/
lemma norm_localCouplingOp_le {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (s : ℝ) :
    ‖C.localCouplingOp j hj0 hjN s‖ ≤ 2 * C.J := by
  rw [localCouplingOp_def]
  calc ‖C.leftDressedBond j hj0 s + C.rightDressedBond j hjN s‖
      ≤ ‖C.leftDressedBond j hj0 s‖ + ‖C.rightDressedBond j hjN s‖ := norm_add_le _ _
    _ ≤ C.J + C.J := add_le_add (C.norm_leftDressedBond_le j hj0 s)
        (C.norm_rightDressedBond_le j hjN s)
    _ = 2 * C.J := by ring

/-- Operator-norm bound $\lVert \overline{H}_B^{ac}(s) \rVert \le 2J$. -/
theorem norm_blockTerm_le {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (a c : Fin d) (s : ℝ) :
    ‖C.blockTerm j hj0 hjN a c s‖ ≤ 2 * C.J := by
  rw [blockTerm_def]
  calc ‖C.siteProj j a * C.localCouplingOp j hj0 hjN s * C.siteProj j c‖
      ≤ ‖C.siteProj j a * C.localCouplingOp j hj0 hjN s‖ * ‖C.siteProj j c‖ := norm_mul_le _ _
    _ ≤ (‖C.siteProj j a‖ * ‖C.localCouplingOp j hj0 hjN s‖) * 1 :=
        mul_le_mul (norm_mul_le _ _) (C.norm_siteProj_le j c) (norm_nonneg _) (by positivity)
    _ ≤ (1 * (2 * C.J)) * 1 := by
        gcongr
        · exact C.norm_siteProj_le j a
        · exact C.norm_localCouplingOp_le j hj0 hjN s
    _ = 2 * C.J := by ring

/-- Operator-norm bound $\lVert \overline{H}_{\mathrm{osc}, j}(s) \rVert \le 2 d (d - 1) J$. -/
theorem norm_oscHamiltonian_le {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (s : ℝ) :
    ‖C.oscHamiltonian j hj0 hjN s‖ ≤ 2 * (d : ℝ) * ((d : ℝ) - 1) * C.J := by
  rw [oscHamiltonian_def]
  by_cases hd0 : d = 0
  · subst hd0
    simp
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    have hcard : (Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 ≠ p.2)).card =
        d * (d - 1) := by
      have hunion : Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 ≠ p.2) ∪
          Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 = p.2) = Finset.univ := by
        ext p
        simp [ne_or_eq]
      have hdisj : Disjoint
          (Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 ≠ p.2))
          (Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 = p.2)) := by
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        exact (Finset.mem_filter.1 hp₁).2 (Finset.mem_filter.1 hp₂).2
      have hpart : (Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 ≠ p.2)).card +
          (Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 = p.2)).card = d * d := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin]
      have hdiag : (Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 = p.2)).card = d := by
        have hbij : (Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 = p.2)).card =
            (Finset.univ : Finset (Fin d)).card := by
          refine Finset.card_bij' (fun p _ ↦ p.1) (fun a _ ↦ (a, a))
            (fun p _ ↦ Finset.mem_univ p.1) (fun a _ ↦ by simp)
            (fun p hp ↦ Prod.ext rfl (Finset.mem_filter.1 hp).2) (fun _ _ ↦ rfl)
        simpa using hbij
      rw [hdiag] at hpart
      have hmul : d * (d - 1) + d = d * d := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
        rw [Nat.succ_eq_add_one]
        simp only [Nat.add_sub_cancel]
        ring
      omega
    calc ‖∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 ≠ p.2),
            Complex.exp (Complex.I *
              ((C.field j * (localEigval (C.hlocal_sa j) p.1 -
                localEigval (C.hlocal_sa j) p.2) : ℝ) : ℂ) *
              (s : ℂ)) • C.blockTerm j hj0 hjN p.1 p.2 s‖
        ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 ≠ p.2),
            ‖Complex.exp (Complex.I *
              ((C.field j * (localEigval (C.hlocal_sa j) p.1 -
                localEigval (C.hlocal_sa j) p.2) : ℝ) : ℂ) *
              (s : ℂ)) • C.blockTerm j hj0 hjN p.1 p.2 s‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 ≠ p.2), 2 * C.J := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          rw [norm_smul]
          have hexp : ‖Complex.exp (Complex.I *
              ((C.field j * (localEigval (C.hlocal_sa j) p.1 -
                localEigval (C.hlocal_sa j) p.2) : ℝ) : ℂ) *
              (s : ℂ))‖ = 1 := by
            have heq : Complex.I *
                ((C.field j * (localEigval (C.hlocal_sa j) p.1 -
                  localEigval (C.hlocal_sa j) p.2) : ℝ) : ℂ) *
                (s : ℂ) =
                (((C.field j * (localEigval (C.hlocal_sa j) p.1 -
                  localEigval (C.hlocal_sa j) p.2) * s : ℝ) : ℂ) * Complex.I) := by
              push_cast
              ring
            rw [heq, Complex.norm_exp_ofReal_mul_I]
          rw [hexp, one_mul]
          exact C.norm_blockTerm_le j hj0 hjN p.1 p.2 s
      _ = ((Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 ≠ p.2)).card : ℝ) * (2 * C.J) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = 2 * (d : ℝ) * ((d : ℝ) - 1) * C.J := by
          rw [hcard]
          have hcast : ((d * (d - 1) : ℕ) : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := by
            rw [Nat.cast_mul, Nat.cast_sub hd1, Nat.cast_one]
          rw [hcast]
          ring

/-- Expansion of $\overline{\mathcal{L}}_{\mathrm{osc}, j}(s)(B)$ as a sum over off-diagonal
block Liouvillians. -/
lemma liouvillian_oscHamiltonian_eq_sum {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (s : ℝ) (B : SpinChainOp N d) :
    liouvillian (C.oscHamiltonian j hj0 hjN) s B =
      ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 ≠ p.2),
        Complex.exp (Complex.I *
          ((C.field j * (localEigval (C.hlocal_sa j) p.1 -
            localEigval (C.hlocal_sa j) p.2) : ℝ) : ℂ) *
          (s : ℂ)) • liouvillian (C.blockTerm j hj0 hjN p.1 p.2) s B := by
  have hfn : C.oscHamiltonian j hj0 hjN = fun r : ℝ ↦
      ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 ≠ p.2),
        Complex.exp (Complex.I *
          ((C.field j * (localEigval (C.hlocal_sa j) p.1 -
            localEigval (C.hlocal_sa j) p.2) : ℝ) : ℂ) *
          (r : ℂ)) • C.blockTerm j hj0 hjN p.1 p.2 r := by
    funext r
    exact C.oscHamiltonian_def j hj0 hjN r
  rw [hfn, liouvillian_finset_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  exact liouvillian_smul_hamiltonian _ _ s B

/-- Time derivative of `leftDressedBond C j hj0 s`. -/
noncomputable def leftDressedBondDeriv {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (s : ℝ) : SpinChainOp N d :=
  let G := (Complex.I * (C.field ⟨j.1 - 1, by omega⟩ : ℂ)) •
    embedSiteOp ⟨j.1 - 1, by omega⟩ (C.localOp ⟨j.1 - 1, by omega⟩)
  (G * C.leftDressedBond j hj0 s - C.leftDressedBond j hj0 s * G) +
    C.toNearestNeighborChain.siteFieldUnitary ⟨j.1 - 1, by omega⟩ s *
      C.bondDeriv ⟨j.1 - 1, by omega⟩ s *
      (C.toNearestNeighborChain.siteFieldUnitary ⟨j.1 - 1, by omega⟩ s).adjoint

/-- Time derivative of `rightDressedBond C j hjN s`. -/
noncomputable def rightDressedBondDeriv {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hjN : j.1 + 1 < N) (s : ℝ) : SpinChainOp N d :=
  let G := (Complex.I * (C.field ⟨j.1 + 1, hjN⟩ : ℂ)) •
    embedSiteOp ⟨j.1 + 1, hjN⟩ (C.localOp ⟨j.1 + 1, hjN⟩)
  (G * C.rightDressedBond j hjN s - C.rightDressedBond j hjN s * G) +
    C.toNearestNeighborChain.siteFieldUnitary ⟨j.1 + 1, hjN⟩ s *
      C.bondDeriv ⟨j.1, by omega⟩ s *
      (C.toNearestNeighborChain.siteFieldUnitary ⟨j.1 + 1, hjN⟩ s).adjoint

/-- Time derivative $\partial_s \overline{H}_B^{ac}(s)$ of the projected block operator. -/
noncomputable def blockTermDeriv {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (a c : Fin d) (s : ℝ) : SpinChainOp N d :=
  C.siteProj j a * (C.leftDressedBondDeriv j hj0 s + C.rightDressedBondDeriv j hjN s) *
    C.siteProj j c

/-- Definitional expansion of `blockTermDeriv`. -/
lemma blockTermDeriv_def {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (a c : Fin d) (s : ℝ) :
    C.blockTermDeriv j hj0 hjN a c s =
      C.siteProj j a * (C.leftDressedBondDeriv j hj0 s + C.rightDressedBondDeriv j hjN s) *
        C.siteProj j c := by
  rfl

private lemma hasDerivAt_dressedBond {N d : ℕ} (C : DisorderedSpinChain N d)
    (site : Fin N) (m : Fin (N - 1)) (s : ℝ) :
    HasDerivAt
      (fun r ↦ C.toNearestNeighborChain.siteFieldUnitary site r * C.bond m r *
        (C.toNearestNeighborChain.siteFieldUnitary site r).adjoint)
      (let G := (Complex.I * (C.field site : ℂ)) • embedSiteOp site (C.localOp site)
       let X := C.toNearestNeighborChain.siteFieldUnitary site s * C.bond m s *
         (C.toNearestNeighborChain.siteFieldUnitary site s).adjoint
       (G * X - X * G) +
         C.toNearestNeighborChain.siteFieldUnitary site s * C.bondDeriv m s *
           (C.toNearestNeighborChain.siteFieldUnitary site s).adjoint) s := by
  let G : SpinChainOp N d := (Complex.I * (C.field site : ℂ)) • embedSiteOp site (C.localOp site)
  have hGadj : G.adjoint = -G := by
    apply ContinuousLinearMap.ext
    intro ψ
    apply ext_inner_right ℂ
    intro φ
    rw [ContinuousLinearMap.adjoint_inner_left, smul_apply, inner_smul_right,
      neg_apply, smul_apply, inner_neg_left, inner_smul_left]
    conv_rhs => rw [← C.hlocal_sa site, embedSiteOp_adjoint, ContinuousLinearMap.adjoint_inner_left]
    simp [Complex.conj_I, Complex.conj_ofReal]
  have hW : HasDerivAt (C.toNearestNeighborChain.siteFieldUnitary site)
      (G * C.toNearestNeighborChain.siteFieldUnitary site s) s := by
    have hfn : C.toNearestNeighborChain.siteFieldUnitary site =
        TauCeti.dysonSeriesLeft (fun _ : ℝ ↦ G) := by
      funext r
      rw [NearestNeighborChain.siteFieldUnitary_def, toNearestNeighborChain_field,
        toNearestNeighborChain_localOp]
    rw [hfn]
    exact TauCeti.hasDerivAt_dysonSeriesLeft (continuous_const : Continuous (fun _ : ℝ ↦ G)) s
  have hWa : HasDerivAt (fun r ↦ (C.toNearestNeighborChain.siteFieldUnitary site r).adjoint)
      (-(C.toNearestNeighborChain.siteFieldUnitary site s).adjoint * G) s := by
    refine (hasDerivAt_adjoint hW).congr_deriv ?_
    rw [adjoint_mul_op, hGadj, mul_neg, neg_mul]
  have hB : HasDerivAt (C.bond m) (C.bondDeriv m s) s := C.hbond_deriv m s
  refine ((hW.mul hB).mul hWa).congr_deriv ?_
  simp only [add_mul, mul_neg, neg_mul, mul_assoc]
  abel

/-- Differentiability of `C.blockTerm j hj0 hjN a c` with derivative `C.blockTermDeriv`. -/
lemma hasDerivAt_blockTerm {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (a c : Fin d) (s : ℝ) :
    HasDerivAt (C.blockTerm j hj0 hjN a c) (C.blockTermDeriv j hj0 hjN a c s) s := by
  have hL : HasDerivAt (C.leftDressedBond j hj0) (C.leftDressedBondDeriv j hj0 s) s := by
    rw [show C.leftDressedBond j hj0 = fun r ↦
        C.toNearestNeighborChain.siteFieldUnitary ⟨j.1 - 1, by omega⟩ r *
          C.bond ⟨j.1 - 1, by omega⟩ r *
          (C.toNearestNeighborChain.siteFieldUnitary ⟨j.1 - 1, by omega⟩ r).adjoint from
        funext (C.leftDressedBond_def j hj0)]
    simpa [leftDressedBond_def, leftDressedBondDeriv] using
      C.hasDerivAt_dressedBond ⟨j.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ s
  have hR : HasDerivAt (C.rightDressedBond j hjN) (C.rightDressedBondDeriv j hjN s) s := by
    rw [show C.rightDressedBond j hjN = fun r ↦
        C.toNearestNeighborChain.siteFieldUnitary ⟨j.1 + 1, hjN⟩ r *
          C.bond ⟨j.1, by omega⟩ r *
          (C.toNearestNeighborChain.siteFieldUnitary ⟨j.1 + 1, hjN⟩ r).adjoint from
        funext (C.rightDressedBond_def j hjN)]
    simpa [rightDressedBond_def, rightDressedBondDeriv] using
      C.hasDerivAt_dressedBond ⟨j.1 + 1, hjN⟩ ⟨j.1, by omega⟩ s
  have hC : HasDerivAt (C.localCouplingOp j hj0 hjN)
      (C.leftDressedBondDeriv j hj0 s + C.rightDressedBondDeriv j hjN s) s := by
    rw [show C.localCouplingOp j hj0 hjN =
        fun r ↦ C.leftDressedBond j hj0 r + C.rightDressedBond j hjN r from
        funext (C.localCouplingOp_def j hj0 hjN)]
    exact hL.add hR
  rw [show C.blockTerm j hj0 hjN a c =
      fun r ↦ C.siteProj j a * C.localCouplingOp j hj0 hjN r * C.siteProj j c from
      funext (C.blockTerm_def j hj0 hjN a c), blockTermDeriv_def]
  exact (hC.const_mul (C.siteProj j a)).mul_const (C.siteProj j c)

/-- Continuity of `C.blockTerm j hj0 hjN a c`. -/
lemma continuous_blockTerm {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (a c : Fin d) :
    Continuous (C.blockTerm j hj0 hjN a c) :=
  continuous_iff_continuousAt.2 fun s ↦ (C.hasDerivAt_blockTerm j hj0 hjN a c s).continuousAt

/-- Continuity of `C.blockTermDeriv j hj0 hjN a c`. -/
lemma continuous_blockTermDeriv {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (a c : Fin d) :
    Continuous (C.blockTermDeriv j hj0 hjN a c) := by
  have hW1 := C.toNearestNeighborChain.continuous_siteFieldUnitary ⟨j.1 - 1, by omega⟩
  have hW1a := continuous_adjoint_op hW1
  have hB1 : Continuous (C.bond ⟨j.1 - 1, by omega⟩) := by
    simpa [toNearestNeighborChain_bond] using
      C.toNearestNeighborChain.hbond_cont ⟨j.1 - 1, by omega⟩
  have hLcont : Continuous (C.leftDressedBond j hj0) := by
    rw [show C.leftDressedBond j hj0 = fun r ↦
        C.toNearestNeighborChain.siteFieldUnitary ⟨j.1 - 1, by omega⟩ r *
          C.bond ⟨j.1 - 1, by omega⟩ r *
          (C.toNearestNeighborChain.siteFieldUnitary ⟨j.1 - 1, by omega⟩ r).adjoint from
        funext (C.leftDressedBond_def j hj0)]
    exact continuous_mul_op (continuous_mul_op hW1 hB1) hW1a
  have hLdcont : Continuous (C.leftDressedBondDeriv j hj0) :=
    continuous_add_op
      (continuous_sub_op (continuous_mul_op continuous_const hLcont)
        (continuous_mul_op hLcont continuous_const))
      (continuous_mul_op (continuous_mul_op hW1 (C.hbond_deriv_cont ⟨j.1 - 1, by omega⟩)) hW1a)
  have hW2 := C.toNearestNeighborChain.continuous_siteFieldUnitary ⟨j.1 + 1, hjN⟩
  have hW2a := continuous_adjoint_op hW2
  have hB2 : Continuous (C.bond ⟨j.1, by omega⟩) := by
    simpa [toNearestNeighborChain_bond] using
      C.toNearestNeighborChain.hbond_cont ⟨j.1, by omega⟩
  have hRcont : Continuous (C.rightDressedBond j hjN) := by
    rw [show C.rightDressedBond j hjN = fun r ↦
        C.toNearestNeighborChain.siteFieldUnitary ⟨j.1 + 1, hjN⟩ r *
          C.bond ⟨j.1, by omega⟩ r *
          (C.toNearestNeighborChain.siteFieldUnitary ⟨j.1 + 1, hjN⟩ r).adjoint from
        funext (C.rightDressedBond_def j hjN)]
    exact continuous_mul_op (continuous_mul_op hW2 hB2) hW2a
  have hRdcont : Continuous (C.rightDressedBondDeriv j hjN) :=
    continuous_add_op
      (continuous_sub_op (continuous_mul_op continuous_const hRcont)
        (continuous_mul_op hRcont continuous_const))
      (continuous_mul_op (continuous_mul_op hW2 (C.hbond_deriv_cont ⟨j.1, by omega⟩)) hW2a)
  rw [show C.blockTermDeriv j hj0 hjN a c = fun s ↦
      C.siteProj j a * (C.leftDressedBondDeriv j hj0 s + C.rightDressedBondDeriv j hjN s) *
        C.siteProj j c from funext (C.blockTermDeriv_def j hj0 hjN a c)]
  exact continuous_mul_op
    (continuous_mul_op continuous_const (continuous_add_op hLdcont hRdcont)) continuous_const

/-- Continuity of `C.fixedHamiltonian j hj0 hjN`. -/
lemma continuous_fixedHamiltonian {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) :
    Continuous (C.fixedHamiltonian j hj0 hjN) := by
  rw [show C.fixedHamiltonian j hj0 hjN =
      fun s ↦ C.outerBondsHamiltonian j s + ∑ a : Fin d, C.blockTerm j hj0 hjN a a s from
      funext (C.fixedHamiltonian_def j hj0 hjN)]
  refine continuous_add_op ?_ ?_
  · refine continuous_sum_op _ _ fun m _ ↦ ?_
    have hW := C.toNearestNeighborChain.continuous_fieldRemovalUnitary
    have hb := C.toNearestNeighborChain.hbond_cont m
    simp_rw [NearestNeighborChain.transformedBond_def]
    exact continuous_mul_op (continuous_mul_op hW hb) (continuous_adjoint_op hW)
  · exact continuous_sum_op _ _ fun a _ ↦ C.continuous_blockTerm j hj0 hjN a a

/-- Self-adjointness of `C.fixedHamiltonian j hj0 hjN s`. -/
lemma adjoint_fixedHamiltonian {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (s : ℝ) :
    (C.fixedHamiltonian j hj0 hjN s).adjoint = C.fixedHamiltonian j hj0 hjN s := by
  rw [fixedHamiltonian_def, map_add, outerBondsHamiltonian, map_sum, map_sum]
  congr 1
  · exact Finset.sum_congr rfl fun m _ ↦ C.toNearestNeighborChain.adjoint_transformedBond m s s
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hLsa : (C.leftDressedBond j hj0 s).adjoint = C.leftDressedBond j hj0 s := by
      rw [leftDressedBond_def, adjoint_mul_op, adjoint_mul_op,
        ContinuousLinearMap.adjoint_adjoint, C.hbond_sa ⟨j.1 - 1, by omega⟩ s]
      simp only [mul_assoc]
    have hRsa : (C.rightDressedBond j hjN s).adjoint = C.rightDressedBond j hjN s := by
      rw [rightDressedBond_def, adjoint_mul_op, adjoint_mul_op,
        ContinuousLinearMap.adjoint_adjoint, C.hbond_sa ⟨j.1, by omega⟩ s]
      simp only [mul_assoc]
    have hCsa : (C.localCouplingOp j hj0 hjN s).adjoint = C.localCouplingOp j hj0 hjN s := by
      rw [localCouplingOp_def, map_add, hLsa, hRsa]
    rw [blockTerm_def, adjoint_mul_op, adjoint_mul_op, C.siteProj_adjoint, hCsa]
    simp only [mul_assoc]

/-- Continuity of `C.oscHamiltonian j hj0 hjN`. -/
lemma continuous_oscHamiltonian {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) :
    Continuous (C.oscHamiltonian j hj0 hjN) := by
  have heq : C.oscHamiltonian j hj0 hjN =
      fun s ↦ C.transformedHamiltonian s - C.fixedHamiltonian j hj0 hjN s := by
    funext s
    exact eq_sub_of_add_eq' (C.transformedHamiltonian_eq_fixed_add_osc j hj0 hjN s).symm
  rw [heq]
  exact continuous_sub_op C.continuous_transformedHamiltonian
    (C.continuous_fixedHamiltonian j hj0 hjN)

/-- Self-adjointness of `C.oscHamiltonian j hj0 hjN s`. -/
lemma adjoint_oscHamiltonian {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (s : ℝ) :
    (C.oscHamiltonian j hj0 hjN s).adjoint = C.oscHamiltonian j hj0 hjN s := by
  have heq : C.oscHamiltonian j hj0 hjN s =
      C.transformedHamiltonian s - C.fixedHamiltonian j hj0 hjN s :=
    eq_sub_of_add_eq' (C.transformedHamiltonian_eq_fixed_add_osc j hj0 hjN s).symm
  rw [heq, map_sub, C.adjoint_transformedHamiltonian s, C.adjoint_fixedHamiltonian j hj0 hjN s]

/-- Support of `C.blockTermDeriv j hj0 hjN a c s` on $\{j - 1, j, j + 1\}$. -/
lemma isSupportedOn_blockTermDeriv {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (a c : Fin d) (s : ℝ) :
    IsSupportedOn ({⟨j.1 - 1, by omega⟩, j, ⟨j.1 + 1, hjN⟩} : Finset (Fin N))
      (C.blockTermDeriv j hj0 hjN a c s) :=
  IsSupportedOn.hasDerivAt (C.hasDerivAt_blockTerm j hj0 hjN a c s)
    (fun r ↦ C.isSupportedOn_blockTerm j hj0 hjN a c r)

private lemma norm_dressedBondDeriv_le {N d : ℕ} (C : DisorderedSpinChain N d)
    (site : Fin N) (m : Fin (N - 1)) {h₀ : ℝ} (hh₀ : |C.field site| ≤ h₀) (s : ℝ) :
    ‖let G := (Complex.I * (C.field site : ℂ)) • embedSiteOp site (C.localOp site)
     let X := C.toNearestNeighborChain.siteFieldUnitary site s * C.bond m s *
       (C.toNearestNeighborChain.siteFieldUnitary site s).adjoint
     (G * X - X * G) +
       C.toNearestNeighborChain.siteFieldUnitary site s * C.bondDeriv m s *
         (C.toNearestNeighborChain.siteFieldUnitary site s).adjoint‖ ≤
      C.ζ * C.J + 2 * h₀ * C.b * C.J := by
  dsimp only
  set G : SpinChainOp N d := (Complex.I * (C.field site : ℂ)) • embedSiteOp site (C.localOp site)
  set X : SpinChainOp N d := C.toNearestNeighborChain.siteFieldUnitary site s * C.bond m s *
    (C.toNearestNeighborChain.siteFieldUnitary site s).adjoint
  have hX : ‖X‖ ≤ C.J := by
    rw [opNorm_unitary_conj
      (C.toNearestNeighborChain.siteFieldUnitary_adjoint_mul_self site s)
      (C.toNearestNeighborChain.siteFieldUnitary_mul_adjoint_self site s)]
    exact C.hbond_norm m s
  have hG : ‖G‖ ≤ h₀ * C.b := by
    by_cases hd0 : d = 0
    · subst hd0
      have hloc0 : C.localOp site = 0 := by
        apply ContinuousLinearMap.ext
        intro ψ
        ext a
        exact Fin.elim0 a
      have hG0 : G = 0 := by
        simp only [G, hloc0]
        have he0 : embedSiteOp site (0 : LocalOp 0) = 0 := by
          simpa using embedSiteOp_smul site (0 : ℂ) (0 : LocalOp 0)
        rw [he0, smul_zero]
      rw [hG0, norm_zero]
      exact mul_nonneg (le_trans (abs_nonneg _) hh₀) C.hb
    · have : NeZero d := ⟨hd0⟩
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        norm_embedSiteOp]
      exact mul_le_mul hh₀ (C.hlocal_norm site) (norm_nonneg _) (le_trans (abs_nonneg _) hh₀)
  have hcomm : ‖G * X - X * G‖ ≤ 2 * h₀ * C.b * C.J := by
    calc ‖G * X - X * G‖
        ≤ ‖G * X‖ + ‖X * G‖ := norm_sub_le _ _
      _ ≤ ‖G‖ * ‖X‖ + ‖X‖ * ‖G‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = 2 * ‖G‖ * ‖X‖ := by ring
      _ ≤ 2 * (h₀ * C.b) * C.J :=
          mul_le_mul (mul_le_mul_of_nonneg_left hG zero_le_two) hX (norm_nonneg _)
            (mul_nonneg zero_le_two (mul_nonneg (le_trans (abs_nonneg _) hh₀) C.hb))
      _ = 2 * h₀ * C.b * C.J := by ring
  have hd : ‖C.toNearestNeighborChain.siteFieldUnitary site s * C.bondDeriv m s *
      (C.toNearestNeighborChain.siteFieldUnitary site s).adjoint‖ ≤ C.ζ * C.J := by
    rw [opNorm_unitary_conj
      (C.toNearestNeighborChain.siteFieldUnitary_adjoint_mul_self site s)
      (C.toNearestNeighborChain.siteFieldUnitary_mul_adjoint_self site s)]
    exact C.hbond_deriv_norm m s
  calc ‖(G * X - X * G) +
          C.toNearestNeighborChain.siteFieldUnitary site s * C.bondDeriv m s *
            (C.toNearestNeighborChain.siteFieldUnitary site s).adjoint‖
      ≤ ‖G * X - X * G‖ +
          ‖C.toNearestNeighborChain.siteFieldUnitary site s * C.bondDeriv m s *
            (C.toNearestNeighborChain.siteFieldUnitary site s).adjoint‖ := norm_add_le _ _
    _ ≤ 2 * h₀ * C.b * C.J + C.ζ * C.J := add_le_add hcomm hd
    _ = C.ζ * C.J + 2 * h₀ * C.b * C.J := by ring

/-- Derivative norm bound $\lVert \partial_s \overline{H}_B^{ac}(s) \rVert \le 2\zeta J + 4 h_0 b J$
when both peripheral sites $j - 1$ and $j + 1$ satisfy $\lvert h_{j \pm 1} \rvert \le h_0$. -/
theorem norm_blockTermDeriv_le {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) {h₀ : ℝ}
    (hhL : |C.field ⟨j.1 - 1, by omega⟩| ≤ h₀) (hhR : |C.field ⟨j.1 + 1, hjN⟩| ≤ h₀)
    (a c : Fin d) (s : ℝ) :
    ‖C.blockTermDeriv j hj0 hjN a c s‖ ≤ 2 * C.ζ * C.J + 4 * h₀ * C.b * C.J := by
  have hh0 : 0 ≤ h₀ := le_trans (abs_nonneg _) hhL
  have hL : ‖C.leftDressedBondDeriv j hj0 s‖ ≤ C.ζ * C.J + 2 * h₀ * C.b * C.J := by
    simpa [leftDressedBond_def, leftDressedBondDeriv] using
      C.norm_dressedBondDeriv_le ⟨j.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ hhL s
  have hR : ‖C.rightDressedBondDeriv j hjN s‖ ≤ C.ζ * C.J + 2 * h₀ * C.b * C.J := by
    simpa [rightDressedBond_def, rightDressedBondDeriv] using
      C.norm_dressedBondDeriv_le ⟨j.1 + 1, hjN⟩ ⟨j.1, by omega⟩ hhR s
  have hmid : ‖C.leftDressedBondDeriv j hj0 s + C.rightDressedBondDeriv j hjN s‖ ≤
      2 * C.ζ * C.J + 4 * h₀ * C.b * C.J := by
    calc ‖C.leftDressedBondDeriv j hj0 s + C.rightDressedBondDeriv j hjN s‖
        ≤ ‖C.leftDressedBondDeriv j hj0 s‖ + ‖C.rightDressedBondDeriv j hjN s‖ :=
          norm_add_le _ _
      _ ≤ (C.ζ * C.J + 2 * h₀ * C.b * C.J) + (C.ζ * C.J + 2 * h₀ * C.b * C.J) :=
          add_le_add hL hR
      _ = 2 * C.ζ * C.J + 4 * h₀ * C.b * C.J := by ring
  have hnonneg : 0 ≤ 2 * C.ζ * C.J + 4 * h₀ * C.b * C.J := by
    have h1 : 0 ≤ 2 * C.ζ * C.J := mul_nonneg (mul_nonneg zero_le_two C.hζ) C.hJ
    have h2 : 0 ≤ 4 * h₀ * C.b * C.J :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hh0) C.hb) C.hJ
    linarith
  rw [blockTermDeriv_def]
  calc ‖C.siteProj j a * (C.leftDressedBondDeriv j hj0 s + C.rightDressedBondDeriv j hjN s) *
          C.siteProj j c‖
      ≤ ‖C.siteProj j a * (C.leftDressedBondDeriv j hj0 s + C.rightDressedBondDeriv j hjN s)‖ *
          ‖C.siteProj j c‖ := norm_mul_le _ _
    _ ≤ (‖C.siteProj j a‖ * ‖C.leftDressedBondDeriv j hj0 s + C.rightDressedBondDeriv j hjN s‖) *
          1 :=
        mul_le_mul (norm_mul_le _ _) (C.norm_siteProj_le j c) (norm_nonneg _) (by positivity)
    _ ≤ (1 * (2 * C.ζ * C.J + 4 * h₀ * C.b * C.J)) * 1 := by
        gcongr
        exact C.norm_siteProj_le j a
    _ = 2 * C.ζ * C.J + 4 * h₀ * C.b * C.J := by ring

end BlockDecomposition

end DisorderedSpinChain

end Papers.arxiv_2409_17242
