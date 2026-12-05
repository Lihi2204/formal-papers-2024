module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Sharma, Minh C. Tran, "Hamiltonian
   Simulation in the Interaction Picture Using the Magnus Expansion", arXiv:2404.02966,
   https://arxiv.org/abs/2404.02966. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02966.Preliminaries
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Multi-Qubit Pauli Basis and Local Projector

This module constructs the single- and multi-qubit Pauli operator basis on the 1D qubit lattice
`Lattice n`, proves the complete Pauli expansion on arbitrary finite supports (used for
`cor:BI` and the Pauli-count bound in Section 3, main.tex:L332), proves the Pauli 1-design twirling
identity, and establishes the local projector `localProjector` (Appendix E, main.tex:L996) together
with its commutator approximation bound (Appendix E, main.tex:L1005–1008).

## Main definitions

* `Papers.arxiv_2404_02966.singlePauli`, `pauliLocal`, `pauliOp`, `singleSitePauli`,
  `pauliCoeff`: single-qubit and multi-qubit Pauli operators and expansion coefficients.
* `localProjector`: canonical conditional expectation (normalized partial trace) onto
  `ball n i r`, equal to the Pauli 1-design twirl over `Lattice n \ ball n i r`.

## Main results

* `pauli_expansion`, `norm_pauliCoeff_le`, `pauli_expansion_global`,
  `pauliOp_eq_prod_singleSitePauli`: complete Pauli-basis expansion with `4^|X|` terms and
  coefficients bounded in modulus by `‖O‖`.
* `pauli_average_eq_conditionalExpectation`, `norm_localProjector_le`,
  `norm_sub_localProjector_le`: Pauli twirling identity, contractivity, and commutator bound
  `‖O - localProjector n i r O‖ ≤ M`.
-/

public section

noncomputable section

open Complex Matrix
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_02966

section PauliBasis

/-- The four single-qubit Pauli matrices indexed by `Fin 4`: `0 ↦ I`, `1 ↦ X`, `2 ↦ Y`, `3 ↦ Z`. -/
def singlePauli : Fin 4 → Matrix Bool Bool ℂ
  | ⟨0, _⟩ => Matrix.of fun a b => if a = b then 1 else 0
  | ⟨1, _⟩ => Matrix.of fun a b => if a = b then 0 else 1
  | ⟨2, _⟩ => Matrix.of fun a b =>
      match a, b with
      | false, true => -Complex.I
      | true, false => Complex.I
      | _, _ => 0
  | ⟨3, _⟩ => Matrix.of fun a b =>
      match a, b with
      | false, false => 1
      | true, true => -1
      | _, _ => 0

/-- Each single-qubit Pauli matrix is Hermitian. -/
lemma singlePauli_isHermitian (p : Fin 4) : (singlePauli p).IsHermitian := by
  ext a b
  fin_cases p <;> cases a <;> cases b <;> simp [singlePauli]

/-- Each single-qubit Pauli matrix squares to the identity. -/
lemma singlePauli_mul_self (p : Fin 4) : singlePauli p * singlePauli p = 1 := by
  ext a b
  fin_cases p <;> cases a <;> cases b <;> simp [singlePauli, Matrix.mul_apply]

/-- Each single-qubit Pauli matrix is unitary. -/
lemma singlePauli_mem_unitary (p : Fin 4) : singlePauli p ∈ unitary (Matrix Bool Bool ℂ) := by
  rw [Unitary.mem_iff]
  have hstar : star (singlePauli p) = singlePauli p := singlePauli_isHermitian p
  simp [hstar, singlePauli_mul_self]

/-- Commutator `[σ_z, σ_x] = 2 i σ_y` on a single qubit. -/
lemma singlePauli_comm_z_x :
    singlePauli 3 * singlePauli 1 - singlePauli 1 * singlePauli 3 =
      (2 * Complex.I) • singlePauli 2 := by
  ext a b
  cases a <;> cases b <;>
    simp [singlePauli, Matrix.mul_apply, mul_assoc, Complex.I_mul_I] <;> norm_num

/-- Single-qubit Pauli completeness/twirling entrywise identity:
`∑_{p ∈ Fin 4} P_p(a, c) * P_p(d, b) = 2` if `a = b ∧ c = d`, and `0` otherwise. -/
lemma singlePauli_sum_mul (a b c d : Bool) :
    ∑ p : Fin 4, singlePauli p a c * singlePauli p d b =
      if a = b ∧ c = d then (2 : ℂ) else 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [Fin.sum_univ_four, singlePauli] <;> ring

/-- Multi-qubit Pauli string on a finite site set `X`. -/
def pauliLocal (X : Finset ℕ) (P : X → Fin 4) : LocalOp X :=
  Matrix.of fun σ τ => ∏ x : X, singlePauli (P x) (σ x) (τ x)

/-- Every multi-qubit Pauli string is Hermitian. -/
lemma pauliLocal_isHermitian (X : Finset ℕ) (P : X → Fin 4) :
    (pauliLocal X P).IsHermitian := by
  ext σ τ
  rw [Matrix.conjTranspose_apply, pauliLocal, Matrix.of_apply, Matrix.of_apply, star_prod]
  refine Finset.prod_congr rfl fun x _ => ?_
  have h := congrFun (congrFun (singlePauli_isHermitian (P x)) (σ x)) (τ x)
  simpa [Matrix.conjTranspose_apply] using h

/-- Every multi-qubit Pauli string squares to the identity. -/
lemma pauliLocal_mul_self (X : Finset ℕ) (P : X → Fin 4) :
    pauliLocal X P * pauliLocal X P = 1 := by
  ext σ τ
  rw [Matrix.mul_apply]
  simp only [pauliLocal, Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun x (b : Bool) =>
    singlePauli (P x) (σ x) b * singlePauli (P x) b (τ x))]
  have hterm : ∀ x : X,
      ∑ b : Bool, singlePauli (P x) (σ x) b * singlePauli (P x) b (τ x) =
      if σ x = τ x then (1 : ℂ) else 0 := by
    intro x
    have h := congrFun (congrFun (singlePauli_mul_self (P x)) (σ x)) (τ x)
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  simp_rw [hterm]
  by_cases h : σ = τ
  · subst h
    simp
  · rw [Matrix.one_apply_ne h]
    obtain ⟨x, hx⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hx])

/-- Every multi-qubit Pauli string is unitary. -/
lemma pauliLocal_mem_unitary (X : Finset ℕ) (P : X → Fin 4) :
    pauliLocal X P ∈ unitary (LocalOp X) := by
  rw [Unitary.mem_iff]
  have hstar : star (pauliLocal X P) = pauliLocal X P := pauliLocal_isHermitian X P
  simp [hstar, pauliLocal_mul_self]

/-- Embedded multi-qubit Pauli operator on `Lattice n` supported on `S ⊆ Lattice n`. -/
def pauliOp {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Lattice n) (P : S → Fin 4) : QubitOp n :=
  TauCeti.QuantumSpin.inclusion hS (pauliLocal S P)

/-- `pauliOp hS P` is supported on `S`. -/
lemma supportedOn_pauliOp {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Lattice n) (P : S → Fin 4) :
    SupportedOn n S (pauliOp hS P) :=
  supportedOn_iff.mpr ⟨hS, pauliLocal S P, rfl⟩

/-- `pauliOp hS P` is Hermitian. -/
lemma pauliOp_isHermitian {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Lattice n) (P : S → Fin 4) :
    (pauliOp hS P).IsHermitian := by
  change star (pauliOp hS P) = pauliOp hS P
  rw [pauliOp, ← map_star, show star (pauliLocal S P) = pauliLocal S P from
    pauliLocal_isHermitian S P]

/-- `pauliOp hS P` squares to `1`. -/
lemma pauliOp_mul_self {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Lattice n) (P : S → Fin 4) :
    pauliOp hS P * pauliOp hS P = 1 := by
  rw [pauliOp, ← map_mul, pauliLocal_mul_self, map_one]

/-- `pauliOp hS P` is unitary. -/
lemma pauliOp_mem_unitary {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Lattice n) (P : S → Fin 4) :
    pauliOp hS P ∈ unitary (QubitOp n) := by
  rw [Unitary.mem_iff]
  have hstar : star (pauliOp hS P) = pauliOp hS P := pauliOp_isHermitian hS P
  simp [hstar, pauliOp_mul_self]

/-- `‖pauliOp hS P‖ = 1`. -/
lemma norm_pauliOp {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Lattice n) (P : S → Fin 4) :
    ‖pauliOp hS P‖ = 1 :=
  norm_of_mem_unitary (pauliOp_mem_unitary hS P)

/-- Single-site Pauli operator acting as `singlePauli p` on site `i ∈ Lattice n` and as the
identity elsewhere. -/
def singleSitePauli {n : ℕ} {i : ℕ} (hi : i ∈ Lattice n) (p : Fin 4) : QubitOp n :=
  pauliOp (Finset.singleton_subset_iff.mpr hi) (fun _ => p)

/-- `singleSitePauli hi p` is supported on `{i}`. -/
lemma supportedOn_singleSitePauli {n : ℕ} {i : ℕ} (hi : i ∈ Lattice n) (p : Fin 4) :
    SupportedOn n {i} (singleSitePauli hi p) :=
  supportedOn_pauliOp _ _

/-- `singleSitePauli hi p` is Hermitian. -/
lemma singleSitePauli_isHermitian {n : ℕ} {i : ℕ} (hi : i ∈ Lattice n) (p : Fin 4) :
    (singleSitePauli hi p).IsHermitian :=
  pauliOp_isHermitian _ _

/-- `singleSitePauli hi p` is unitary. -/
lemma singleSitePauli_mem_unitary {n : ℕ} {i : ℕ} (hi : i ∈ Lattice n) (p : Fin 4) :
    singleSitePauli hi p ∈ unitary (QubitOp n) :=
  pauliOp_mem_unitary _ _

/-- `‖singleSitePauli hi p‖ = 1`. -/
lemma norm_singleSitePauli {n : ℕ} {i : ℕ} (hi : i ∈ Lattice n) (p : Fin 4) :
    ‖singleSitePauli hi p‖ = 1 :=
  norm_pauliOp _ _

/-- Matrix-entry formula for `pauliOp hS P`. -/
lemma pauliOp_apply {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Lattice n) (P : S → Fin 4)
    (σ τ : Lattice n → Bool) :
    pauliOp hS P σ τ =
      if ∀ i : Lattice n, (i : ℕ) ∉ S → σ i = τ i then
        ∏ x : S, singlePauli (P x) (σ ⟨x.1, hS x.2⟩) (τ ⟨x.1, hS x.2⟩)
      else 0 := by
  simp [pauliOp, TauCeti.QuantumSpin.inclusion_apply, pauliLocal, Finset.restrict₂]

/-- Two single-site Pauli operators on distinct sites commute. -/
lemma commute_singleSitePauli {n : ℕ} {i j : ℕ} (hi : i ∈ Lattice n) (hj : j ∈ Lattice n)
    (hne : i ≠ j) (p q : Fin 4) :
    Commute (singleSitePauli hi p) (singleSitePauli hj q) :=
  commute_of_supportedOn_disjoint (Finset.disjoint_singleton.mpr hne)
    (supportedOn_singleSitePauli hi p) (supportedOn_singleSitePauli hj q)

/-- Commutator `[Z_i, X_i] = 2 i Y_i` for single-site Pauli operators on site `i ∈ Lattice n`. -/
lemma lie_singleSitePauli_z_x {n i : ℕ} (hi : i ∈ Lattice n) :
    ⁅singleSitePauli hi 3, singleSitePauli hi 1⁆ = (2 * Complex.I) • singleSitePauli hi 2 := by
  unfold singleSitePauli pauliOp
  rw [Ring.lie_def, ← map_mul, ← map_mul, ← map_sub, ← map_smul]
  congr 1
  ext σ τ
  have himem : i ∈ ({i} : Finset ℕ) := Finset.mem_singleton_self i
  let e : (↥({i} : Finset ℕ) → Bool) ≃ Bool :=
    { toFun := fun f => f ⟨i, himem⟩
      invFun := fun b _ => b
      left_inv := fun f => funext fun ⟨x, hx⟩ => by
        have hxi : x = i := Finset.mem_singleton.mp hx
        subst hxi; rfl
      right_inv := fun _ => rfl }
  have hsingle : ∀ (p : Fin 4) (u v : ↥({i} : Finset ℕ) → Bool),
      pauliLocal {i} (fun _ => p) u v = singlePauli p (u ⟨i, himem⟩) (v ⟨i, himem⟩) := by
    intro p u v
    rw [pauliLocal, Matrix.of_apply]
    have huniv : (Finset.univ : Finset ↥({i} : Finset ℕ)) = {⟨i, himem⟩} := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      exact Finset.mem_singleton.mp hx
    rw [huniv, Finset.prod_singleton]
  have hmul : ∀ p q : Fin 4,
      (pauliLocal {i} (fun _ => p) * pauliLocal {i} (fun _ => q)) σ τ =
        (singlePauli p * singlePauli q) (σ ⟨i, himem⟩) (τ ⟨i, himem⟩) := by
    intro p q
    rw [Matrix.mul_apply, Matrix.mul_apply, ← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hsingle, hsingle]
    rfl
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hmul, hsingle]
  have hbase := congrFun (congrFun singlePauli_comm_z_x (σ ⟨i, himem⟩)) (τ ⟨i, himem⟩)
  simpa [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using hbase

/-- Splitting off a single site from a multi-qubit Pauli string. -/
private lemma pauliOp_insert {n a : ℕ} {T : Finset ℕ} (ha : a ∉ T)
    (hT : insert a T ⊆ Lattice n) (Q : ↥(insert a T) → Fin 4) :
    pauliOp hT Q =
      singleSitePauli (hT (Finset.mem_insert_self a T)) (Q ⟨a, Finset.mem_insert_self a T⟩) *
        pauliOp ((Finset.subset_insert a T).trans hT)
          (fun x => Q ⟨x.1, Finset.mem_insert_of_mem x.2⟩) := by
  have hTsub : T ⊆ Lattice n := (Finset.subset_insert a T).trans hT
  have haLat : a ∈ Lattice n := hT (Finset.mem_insert_self a T)
  let Q' : T → Fin 4 := fun x => Q ⟨x.1, Finset.mem_insert_of_mem x.2⟩
  ext σ τ
  let ρ : Lattice n → Bool := fun i => if (i : ℕ) = a then τ i else σ i
  rw [Matrix.mul_apply, Finset.sum_eq_single ρ]
  · rw [pauliOp_apply, singleSitePauli, pauliOp_apply, pauliOp_apply]
    have hagree1 : ∀ i : Lattice n, (i : ℕ) ∉ ({a} : Finset ℕ) → σ i = ρ i := by
      intro i hi
      simp only [Finset.mem_singleton] at hi
      simp [ρ, hi]
    have hcond : (∀ i : Lattice n, (i : ℕ) ∉ T → ρ i = τ i) ↔
        (∀ i : Lattice n, (i : ℕ) ∉ insert a T → σ i = τ i) := by
      constructor
      · intro h i hi
        rw [Finset.mem_insert, not_or] at hi
        simpa [ρ, hi.1] using h i hi.2
      · intro h i hi
        by_cases hia : (i : ℕ) = a
        · simp [ρ, hia]
        · simpa [ρ, hia] using h i (by simp [hia, hi])
    have hite1 : (if ∀ i : Lattice n, (i : ℕ) ∉ ({a} : Finset ℕ) → σ i = ρ i then
          ∏ x : ({a} : Finset ℕ), singlePauli (Q ⟨a, Finset.mem_insert_self a T⟩)
            (σ ⟨x.1, Finset.singleton_subset_iff.mpr haLat x.2⟩)
            (ρ ⟨x.1, Finset.singleton_subset_iff.mpr haLat x.2⟩) else 0) =
        singlePauli (Q ⟨a, Finset.mem_insert_self a T⟩) (σ ⟨a, haLat⟩) (τ ⟨a, haLat⟩) := by
      split_ifs
      have huniv : (Finset.univ : Finset ↥({a} : Finset ℕ)) =
          {⟨a, Finset.mem_singleton_self a⟩} := by
        ext ⟨x, hx⟩
        simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
        exact Finset.mem_singleton.mp hx
      rw [huniv, Finset.prod_singleton]
      simp [ρ]
    rw [hite1]
    by_cases hall : ∀ i : Lattice n, (i : ℕ) ∉ insert a T → σ i = τ i
    · have hallT : ∀ i : Lattice n, (i : ℕ) ∉ T → ρ i = τ i := hcond.mpr hall
      split_ifs
      have hright : ∏ x : T, singlePauli (Q' x) (ρ ⟨x.1, hTsub x.2⟩) (τ ⟨x.1, hTsub x.2⟩) =
          ∏ x : T, singlePauli (Q ⟨x.1, Finset.mem_insert_of_mem x.2⟩)
            (σ ⟨x.1, hTsub x.2⟩) (τ ⟨x.1, hTsub x.2⟩) := by
        refine Finset.prod_congr rfl fun x _ => ?_
        have hxa : (x : ℕ) ≠ a := fun h => ha (h ▸ x.2)
        simp [Q', ρ, hxa]
      rw [hright, Finset.univ_eq_attach, Finset.univ_eq_attach, Finset.attach_insert,
        Finset.prod_insert (by simp [ha]), Finset.prod_image]
      intro x _ y _ hxy
      exact Subtype.ext (congrArg (fun z : ↥(insert a T) => z.1) hxy)
    · have hnotT : ¬ ∀ i : Lattice n, (i : ℕ) ∉ T → ρ i = τ i := fun h => hall (hcond.mp h)
      split_ifs
      simp
  · intro ρ' _ hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    rw [singleSitePauli, pauliOp_apply, pauliOp_apply]
    by_cases hia : (i : ℕ) = a
    · have hnot : ¬ ∀ j : Lattice n, (j : ℕ) ∉ T → ρ' j = τ j := fun h =>
        hi (by simpa [ρ, hia] using h i (hia.symm ▸ ha))
      have hzero : (if ∀ j : Lattice n, (j : ℕ) ∉ T → ρ' j = τ j then
          ∏ x : T, singlePauli (Q' x) (ρ' ⟨x.1, hTsub x.2⟩) (τ ⟨x.1, hTsub x.2⟩) else 0) = 0 := by
        split_ifs
        rfl
      rw [hzero, mul_zero]
    · have hnot : ¬ ∀ j : Lattice n, (j : ℕ) ∉ ({a} : Finset ℕ) → σ j = ρ' j := fun h =>
        hi (by simpa [ρ, hia] using (h i (by simp [hia])).symm)
      have hzero : (if ∀ j : Lattice n, (j : ℕ) ∉ ({a} : Finset ℕ) → σ j = ρ' j then
          ∏ x : ({a} : Finset ℕ), singlePauli (Q ⟨a, Finset.mem_insert_self a T⟩)
            (σ ⟨x.1, Finset.singleton_subset_iff.mpr haLat x.2⟩)
            (ρ' ⟨x.1, Finset.singleton_subset_iff.mpr haLat x.2⟩) else 0) = 0 := by
        split_ifs
        rfl
      rw [hzero, zero_mul]
  · simp

private lemma pauli_pairwise {n : ℕ} (T : Finset ℕ) (hT : T ⊆ Lattice n) (Q : T → Fin 4) :
    (T : Set ℕ).Pairwise
      (Function.onFun Commute fun x =>
        if hx : x ∈ T then singleSitePauli (hT hx) (Q ⟨x, hx⟩) else 1) := by
  intro a ha b hb hab
  rw [Finset.mem_coe] at ha hb
  dsimp only [Function.onFun]
  split_ifs
  exact commute_singleSitePauli (hT ha) (hT hb) hab _ _

/-- Factorizing `pauliOp hS P` as a finite product of single-site Pauli operators. -/
lemma pauliOp_eq_prod_singleSitePauli {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Lattice n)
    (P : S → Fin 4) :
    pauliOp hS P =
      S.noncommProd
        (fun x => if hx : x ∈ S then singleSitePauli (hS hx) (P ⟨x, hx⟩) else 1)
        (fun a ha b hb hab => by
          rw [Finset.mem_coe] at ha hb
          dsimp only [Function.onFun]
          split_ifs
          exact commute_singleSitePauli (hS ha) (hS hb) hab _ _) := by
  classical
  have hgen : ∀ (T : Finset ℕ) (hT : T ⊆ Lattice n) (Q : T → Fin 4),
      pauliOp hT Q = T.noncommProd
        (fun x => if hx : x ∈ T then singleSitePauli (hT hx) (Q ⟨x, hx⟩) else 1)
        (pauli_pairwise T hT Q) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro hT Q
      rw [Finset.noncommProd_empty]
      ext σ τ
      rw [pauliOp_apply]
      by_cases h : σ = τ
      · subst h; simp
      · rw [Matrix.one_apply_ne h]
        split_ifs with hall
        · exact (h (funext fun i => hall i (Finset.notMem_empty _))).elim
        · rfl
    | insert a T ha ih =>
      intro hT Q
      have hTsub : T ⊆ Lattice n := (Finset.subset_insert a T).trans hT
      let Q' : T → Fin 4 := fun x => Q ⟨x.1, Finset.mem_insert_of_mem x.2⟩
      rw [pauliOp_insert ha hT Q, ih hTsub Q']
      rw [Finset.noncommProd_insert_of_notMem T a _ _ ha]
      simp only [Finset.mem_insert_self, ↓reduceDIte]
      congr 1
      refine Finset.noncommProd_congr rfl (fun x hx => ?_) _
      have hxins : x ∈ insert a T := Finset.mem_insert_of_mem hx
      simp [hx, hxins, Q']
  exact hgen S hS P

/-- Coefficient of `pauliLocal X P` in the Pauli-basis expansion of `O₀ : LocalOp X`. -/
def pauliCoeff (X : Finset ℕ) (O₀ : LocalOp X) (P : X → Fin 4) : ℂ :=
  ((2 : ℂ) ^ X.card)⁻¹ * Matrix.trace (pauliLocal X P * O₀)

/-- Pauli-basis expansion of any local operator `O₀ : LocalOp X`. -/
theorem pauli_expansion (X : Finset ℕ) (O₀ : LocalOp X) :
    ∑ P : X → Fin 4, pauliCoeff X O₀ P • pauliLocal X P = O₀ := by
  ext σ τ
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pauliCoeff]
  have h1 : ∑ P : X → Fin 4,
      ((2 : ℂ) ^ X.card)⁻¹ * Matrix.trace (pauliLocal X P * O₀) * pauliLocal X P σ τ =
      ((2 : ℂ) ^ X.card)⁻¹ *
        ∑ α : X → Bool, ∑ β : X → Bool,
          O₀ β α * ∑ P : X → Fin 4, pauliLocal X P α β * pauliLocal X P σ τ := by
    rw [Finset.mul_sum]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    ring
  rw [h1]
  have hinner : ∀ α β : X → Bool,
      ∑ P : X → Fin 4, pauliLocal X P α β * pauliLocal X P σ τ =
        if α = τ ∧ β = σ then (2 : ℂ) ^ X.card else 0 := by
    intro α β
    simp only [pauliLocal, Matrix.of_apply, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun x (p : Fin 4) =>
      singlePauli p (α x) (β x) * singlePauli p (σ x) (τ x))]
    simp_rw [singlePauli_sum_mul]
    by_cases h : α = τ ∧ β = σ
    · rcases h with ⟨rfl, rfl⟩
      simp
    · simp only [h, ↓reduceIte]
      have hex : ∃ x : X, ¬ (α x = τ x ∧ β x = σ x) := by
        by_contra hall
        push Not at hall
        exact h ⟨funext fun x => (hall x).1, funext fun x => (hall x).2⟩
      rcases hex with ⟨x, hx⟩
      exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hx])
  simp_rw [hinner]
  have hsum : ∑ α : X → Bool, ∑ β : X → Bool,
      O₀ β α * (if α = τ ∧ β = σ then (2 : ℂ) ^ X.card else 0) =
      O₀ σ τ * (2 : ℂ) ^ X.card := by
    rw [Finset.sum_eq_single τ]
    · rw [Finset.sum_eq_single σ]
      · simp
      · intro β _ hβ
        simp [hβ]
      · simp
    · intro α _ hα
      refine Finset.sum_eq_zero fun β _ => ?_
      simp [hα]
    · simp
  rw [hsum]
  have hpow : ((2 : ℂ) ^ X.card) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hpow]

/-- Every Pauli coefficient of `O₀ : LocalOp X` has modulus at most `‖O₀‖`. -/
lemma norm_pauliCoeff_le (X : Finset ℕ) (O₀ : LocalOp X) (P : X → Fin 4) :
    ‖pauliCoeff X O₀ P‖ ≤ ‖O₀‖ := by
  have hcard : (Fintype.card (X → Bool) : ℂ) = (2 : ℂ) ^ X.card := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    push_cast
    rfl
  rw [pauliCoeff, ← hcard]
  calc ‖((Fintype.card (X → Bool) : ℂ))⁻¹ * Matrix.trace (pauliLocal X P * O₀)‖
      ≤ ‖pauliLocal X P * O₀‖ := Matrix.norm_normalized_trace_le_l2_opNorm _
    _ = ‖O₀‖ := norm_mul_left_of_mem_unitary (pauliLocal_mem_unitary X P) O₀

/-- The Pauli coefficients of a Hermitian local operator are real. -/
lemma pauliCoeff_conj_eq (X : Finset ℕ) {O₀ : LocalOp X} (hO₀ : O₀.IsHermitian)
    (P : X → Fin 4) : star (pauliCoeff X O₀ P) = pauliCoeff X O₀ P := by
  have htr : star (Matrix.trace (pauliLocal X P * O₀)) = Matrix.trace (pauliLocal X P * O₀) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hO₀.eq,
      (pauliLocal_isHermitian X P).eq, Matrix.trace_mul_comm]
  simp [pauliCoeff, htr]

/-- Every operator supported on `X` expands into `4^|X|` Pauli strings with coefficients bounded
by `‖O‖`. -/
lemma pauli_expansion_global {n : ℕ} {X : Finset ℕ} {O : QubitOp n} (hO : SupportedOn n X O) :
    ∃ (hX : X ⊆ Lattice n) (c : (X → Fin 4) → ℂ),
      O = ∑ P : X → Fin 4, c P • pauliOp hX P ∧
      (∀ P, ‖c P‖ ≤ ‖O‖) ∧
      (O.IsHermitian → ∀ P, star (c P) = c P) := by
  rcases supportedOn_iff.mp hO with ⟨hX, O₀, rfl⟩
  refine ⟨hX, pauliCoeff X O₀, ?_, ?_, ?_⟩
  · conv_lhs => rw [← pauli_expansion X O₀]
    rw [map_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [map_smul, pauliOp]
  · intro P
    rw [norm_inclusion_eq]
    exact norm_pauliCoeff_le X O₀ P
  · intro hHerm P
    have hO₀ : O₀.IsHermitian := by
      apply TauCeti.QuantumSpin.inclusion_injective hX
      change (TauCeti.QuantumSpin.inclusion hX) (star O₀) = _
      rw [map_star]
      exact hHerm
    exact pauliCoeff_conj_eq X hO₀ P

end PauliBasis

section LocalProjector

/-- Pauli 1-design twirling identity: averaging `P O P` over all Pauli strings supported on the
complement `Lattice n \ X` yields the canonical conditional expectation onto `X`. -/
theorem pauli_average_eq_conditionalExpectation {n : ℕ} {X : Finset ℕ} (hX : X ⊆ Lattice n)
    (O : QubitOp n) :
    ((4 : ℂ) ^ (Lattice n \ X).card)⁻¹ •
      ∑ P : (↥(Lattice n \ X) → Fin 4),
        pauliOp Finset.sdiff_subset P * O * pauliOp Finset.sdiff_subset P =
    TauCeti.QuantumSpin.inclusion hX (TauCeti.QuantumSpin.expectation hX O) := by
  classical
  let Y : Finset ℕ := Lattice n \ X
  have hY : Y ⊆ Lattice n := Finset.sdiff_subset
  ext σ τ
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hexp : ∑ P : (Y → Fin 4), (pauliOp hY P * O * pauliOp hY P) σ τ =
      ∑ α : Lattice n → Bool, ∑ β : Lattice n → Bool,
        O α β * ∑ P : (Y → Fin 4), pauliOp hY P σ α * pauliOp hY P β τ := by
    have h1 : ∀ P : (Y → Fin 4), (pauliOp hY P * O * pauliOp hY P) σ τ =
        ∑ α : Lattice n → Bool, ∑ β : Lattice n → Bool,
          O α β * (pauliOp hY P σ α * pauliOp hY P β τ) := by
      intro P
      simp_rw [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.mul_sum]
  rw [hexp]
  have hinner : ∀ α β : Lattice n → Bool,
      ∑ P : (Y → Fin 4), pauliOp hY P σ α * pauliOp hY P β τ =
        if (∀ i : Lattice n, (i : ℕ) ∈ X → σ i = α i) ∧
           (∀ i : Lattice n, (i : ℕ) ∈ X → β i = τ i) ∧
           (∀ i : Lattice n, (i : ℕ) ∉ X → σ i = τ i) ∧
           (∀ i : Lattice n, (i : ℕ) ∉ X → α i = β i) then
          (2 : ℂ) ^ Y.card
        else 0 := by
    intro α β
    have hmem : ∀ i : Lattice n, (i : ℕ) ∉ Y ↔ (i : ℕ) ∈ X := by
      intro i
      simp [Y, i.2]
    by_cases hXeq : (∀ i : Lattice n, (i : ℕ) ∈ X → σ i = α i) ∧
        (∀ i : Lattice n, (i : ℕ) ∈ X → β i = τ i)
    · have hterm : ∀ P : (Y → Fin 4),
          pauliOp hY P σ α * pauliOp hY P β τ =
          ∏ y : Y, singlePauli (P y) (σ ⟨y.1, hY y.2⟩) (α ⟨y.1, hY y.2⟩) *
            singlePauli (P y) (β ⟨y.1, hY y.2⟩) (τ ⟨y.1, hY y.2⟩) := by
        intro P
        rw [pauliOp_apply, pauliOp_apply]
        have h1 : ∀ i : Lattice n, (i : ℕ) ∉ Y → σ i = α i := fun i hi =>
          hXeq.1 i ((hmem i).mp hi)
        have h2 : ∀ i : Lattice n, (i : ℕ) ∉ Y → β i = τ i := fun i hi =>
          hXeq.2 i ((hmem i).mp hi)
        split_ifs
        rw [← Finset.prod_mul_distrib]
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun (y : Y) (p : Fin 4) =>
        singlePauli p (σ ⟨y.1, hY y.2⟩) (α ⟨y.1, hY y.2⟩) *
          singlePauli p (β ⟨y.1, hY y.2⟩) (τ ⟨y.1, hY y.2⟩))]
      simp_rw [singlePauli_sum_mul]
      by_cases hYeq : (∀ i : Lattice n, (i : ℕ) ∉ X → σ i = τ i) ∧
          (∀ i : Lattice n, (i : ℕ) ∉ X → α i = β i)
      · have hall4 : (∀ i : Lattice n, (i : ℕ) ∈ X → σ i = α i) ∧
            (∀ i : Lattice n, (i : ℕ) ∈ X → β i = τ i) ∧
            (∀ i : Lattice n, (i : ℕ) ∉ X → σ i = τ i) ∧
            (∀ i : Lattice n, (i : ℕ) ∉ X → α i = β i) :=
          ⟨hXeq.1, hXeq.2, hYeq.1, hYeq.2⟩
        split_ifs
        have hall : ∀ y : Y,
            σ ⟨y.1, hY y.2⟩ = τ ⟨y.1, hY y.2⟩ ∧ α ⟨y.1, hY y.2⟩ = β ⟨y.1, hY y.2⟩ := by
          intro y
          have hyX : (y : ℕ) ∉ X := (Finset.mem_sdiff.mp y.2).2
          exact ⟨hYeq.1 ⟨y.1, hY y.2⟩ hyX, hYeq.2 ⟨y.1, hY y.2⟩ hyX⟩
        simp [hall]
      · split_ifs with hgoal
        · exact (hYeq ⟨hgoal.2.2.1, hgoal.2.2.2⟩).elim
        · have hex : ∃ y : Y, ¬ (σ ⟨y.1, hY y.2⟩ = τ ⟨y.1, hY y.2⟩ ∧
              α ⟨y.1, hY y.2⟩ = β ⟨y.1, hY y.2⟩) := by
            by_contra hall
            push Not at hall
            apply hYeq
            constructor
            · intro i hi
              exact (hall ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩).1
            · intro i hi
              exact (hall ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩).2
          rcases hex with ⟨y, hy⟩
          exact Finset.prod_eq_zero (Finset.mem_univ y) (by simp [hy])
    · split_ifs with hgoal
      · exact (hXeq ⟨hgoal.1, hgoal.2.1⟩).elim
      · refine Finset.sum_eq_zero fun P _ => ?_
        rw [pauliOp_apply, pauliOp_apply]
        split_ifs with h1 h2
        · exfalso
          exact hXeq ⟨fun i hi => h1 i ((hmem i).mpr hi), fun i hi => h2 i ((hmem i).mpr hi)⟩
        · simp
        · simp
        · simp
  simp_rw [hinner]
  rw [TauCeti.QuantumSpin.inclusion_apply, TauCeti.QuantumSpin.expectation_apply,
    Matrix.smul_apply, smul_eq_mul, TauCeti.QuantumSpin.partialTrace_apply]
  have hcard : Fintype.card ({i : Lattice n // (i : ℕ) ∉ X} → Bool) = 2 ^ Y.card := by
    rw [Fintype.card_fun, Fintype.card_bool]
    congr 1
    let e : {i : Lattice n // (i : ℕ) ∉ X} ≃ Y :=
      { toFun := fun i => ⟨i.1.1, Finset.mem_sdiff.mpr ⟨i.1.2, i.2⟩⟩
        invFun := fun y => ⟨⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩, (Finset.mem_sdiff.mp y.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_coe]
  by_cases hστ : ∀ i : Lattice n, (i : ℕ) ∉ X → σ i = τ i
  · split_ifs
    let σ₀ : X → Bool := Finset.restrict₂ (π := fun _ => Bool) hX σ
    let τ₀ : X → Bool := Finset.restrict₂ (π := fun _ => Bool) hX τ
    let αOf : ({i : Lattice n // (i : ℕ) ∉ X} → Bool) → (Lattice n → Bool) :=
      fun ζ => (TauCeti.QuantumSpin.configurationEquiv hX).symm (σ₀, ζ)
    let βOf : ({i : Lattice n // (i : ℕ) ∉ X} → Bool) → (Lattice n → Bool) :=
      fun ζ => (TauCeti.QuantumSpin.configurationEquiv hX).symm (τ₀, ζ)
    have hsum_eq :
        ∑ α : Lattice n → Bool, ∑ β : Lattice n → Bool,
          O α β * (if (∀ i : Lattice n, (i : ℕ) ∈ X → σ i = α i) ∧
                      (∀ i : Lattice n, (i : ℕ) ∈ X → β i = τ i) ∧
                      (∀ i : Lattice n, (i : ℕ) ∉ X → σ i = τ i) ∧
                      (∀ i : Lattice n, (i : ℕ) ∉ X → α i = β i) then
                    (2 : ℂ) ^ Y.card else 0) =
        (2 : ℂ) ^ Y.card * ∑ ζ : {i : Lattice n // (i : ℕ) ∉ X} → Bool,
          O (αOf ζ) (βOf ζ) := by
      rw [Finset.mul_sum]
      rw [← (TauCeti.QuantumSpin.configurationEquiv hX).symm.sum_comp]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single σ₀]
      · refine Finset.sum_congr rfl fun ζ _ => ?_
        rw [Finset.sum_eq_single (βOf ζ)]
        · have hcond : (∀ i : Lattice n, (i : ℕ) ∈ X → σ i = αOf ζ i) ∧
              (∀ i : Lattice n, (i : ℕ) ∈ X → βOf ζ i = τ i) ∧
              (∀ i : Lattice n, (i : ℕ) ∉ X → σ i = τ i) ∧
              (∀ i : Lattice n, (i : ℕ) ∉ X → αOf ζ i = βOf ζ i) := by
            refine ⟨?_, ?_, hστ, ?_⟩
            · intro i hi
              simp [αOf, σ₀, TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem hX _ hi,
                Finset.restrict₂]
            · intro i hi
              simp [βOf, τ₀, TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem hX _ hi,
                Finset.restrict₂]
            · intro i hi
              simp [αOf, βOf,
                TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem hX _ hi]
          split_ifs with hc
          · exact mul_comm _ _
          · exact (hc hcond).elim
        · intro β _ hβ
          split_ifs with hc
          · exfalso
            apply hβ
            ext i
            dsimp only [βOf]
            by_cases hi : (i : ℕ) ∈ X
            · rw [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem hX _ hi]
              simpa [τ₀, Finset.restrict₂] using hc.2.1 i hi
            · rw [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem hX _ hi]
              have hαi := TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem hX (σ₀, ζ) hi
              exact (hc.2.2.2 i hi).symm.trans hαi
          · exact mul_zero _
        · simp
      · intro σ₁ _ hσ₁
        refine Finset.sum_eq_zero fun ζ _ => Finset.sum_eq_zero fun β _ => ?_
        split_ifs with hc
        · exfalso
          apply hσ₁
          ext ⟨x, hx⟩
          have h1' := hc.1 ⟨x, hX hx⟩ hx
          rw [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem hX _ hx] at h1'
          exact h1'.symm
        · exact mul_zero _
      · simp
    rw [hsum_eq, hcard]
    have h4 : ((4 : ℂ) ^ Y.card)⁻¹ * (2 : ℂ) ^ Y.card = (((2 ^ Y.card : ℕ) : ℂ))⁻¹ := by
      have h2ne : (2 : ℂ) ^ Y.card ≠ 0 := pow_ne_zero _ (by norm_num)
      have h4eq : (4 : ℂ) ^ Y.card = (2 : ℂ) ^ Y.card * (2 : ℂ) ^ Y.card := by
        rw [← mul_pow]; norm_num
      push_cast
      rw [h4eq]
      field_simp [h2ne]
    rw [← mul_assoc, h4]
  · split_ifs
    have hzero : ∀ α β : Lattice n → Bool,
        O α β * (if (∀ i : Lattice n, (i : ℕ) ∈ X → σ i = α i) ∧
                    (∀ i : Lattice n, (i : ℕ) ∈ X → β i = τ i) ∧
                    (∀ i : Lattice n, (i : ℕ) ∉ X → σ i = τ i) ∧
                    (∀ i : Lattice n, (i : ℕ) ∉ X → α i = β i) then
                  (2 : ℂ) ^ Y.card else 0) = 0 := by
      intro α β
      split_ifs with hc
      · exact (hστ hc.2.2.1).elim
      · exact mul_zero _
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun α _ =>
      Finset.sum_eq_zero fun β _ => hzero α β)

/-- The local projector `ℙ_{i, r}` onto the lattice ball `ball n i r` (Appendix E, main.tex:L996),
defined as the canonical conditional expectation (normalized partial trace over the complement),
which equals both the Pauli 1-design twirl and the Haar unitary twirl over `Lattice n \ ball n i r`.
-/
def localProjector (n i r : ℕ) (O : QubitOp n) : QubitOp n :=
  TauCeti.QuantumSpin.inclusion (ball_subset_lattice n i r)
    (TauCeti.QuantumSpin.expectation (ball_subset_lattice n i r) O)

/-- Explicit Pauli-twirling formula for `localProjector n i r O`. -/
lemma localProjector_eq_pauli_average (n i r : ℕ) (O : QubitOp n) :
    localProjector n i r O =
      ((4 : ℂ) ^ (Lattice n \ ball n i r).card)⁻¹ •
        ∑ P : ↥(Lattice n \ ball n i r) → Fin 4,
          pauliOp Finset.sdiff_subset P * O * pauliOp Finset.sdiff_subset P := by
  rw [localProjector, pauli_average_eq_conditionalExpectation]

/-- `localProjector n i r O` is supported on `ball n i r`. -/
lemma supportedOn_localProjector (n i r : ℕ) (O : QubitOp n) :
    SupportedOn n (ball n i r) (localProjector n i r O) :=
  supportedOn_iff.mpr ⟨ball_subset_lattice n i r, _, rfl⟩

/-- `localProjector n i r` preserves Hermiticity. -/
lemma localProjector_isHermitian (n i r : ℕ) {O : QubitOp n} (hO : O.IsHermitian) :
    (localProjector n i r O).IsHermitian := by
  change star (localProjector n i r O) = localProjector n i r O
  rw [localProjector, ← map_star]
  congr 1
  change (TauCeti.QuantumSpin.expectation (ball_subset_lattice n i r) O)ᴴ = _
  rw [← TauCeti.QuantumSpin.expectation_conjTranspose, hO.eq]

/-- `localProjector n i r` fixes every operator already supported on `ball n i r`. -/
lemma localProjector_of_supportedOn {n i r : ℕ} {O : QubitOp n}
    (hO : SupportedOn n (ball n i r) O) : localProjector n i r O = O := by
  rcases supportedOn_iff.mp hO with ⟨_, O₀, rfl⟩
  rw [localProjector, TauCeti.QuantumSpin.expectation_inclusion]

/-- `localProjector n i r` is the identity once `n ≤ r` and `i ∈ Lattice n`. -/
lemma localProjector_eq_self_of_le {n i r : ℕ} (hi : i ∈ Lattice n) (hr : n ≤ r)
    (O : QubitOp n) : localProjector n i r O = O := by
  apply localProjector_of_supportedOn
  rw [ball_eq_lattice_of_le hi hr]
  exact supportedOn_lattice O

/-- `localProjector n i r` is a linear contraction: `‖localProjector n i r O‖ ≤ ‖O‖`. -/
lemma norm_localProjector_le (n i r : ℕ) (O : QubitOp n) :
    ‖localProjector n i r O‖ ≤ ‖O‖ := by
  let Y : Finset ℕ := Lattice n \ ball n i r
  have hY : Y ⊆ Lattice n := Finset.sdiff_subset
  have havg : localProjector n i r O =
      ((4 : ℂ) ^ Y.card)⁻¹ • ∑ P : Y → Fin 4, pauliOp hY P * O * pauliOp hY P :=
    (pauli_average_eq_conditionalExpectation (ball_subset_lattice n i r) O).symm
  rw [havg]
  have hcard_pos : (0 : ℝ) < (4 : ℝ) ^ Y.card := by positivity
  rw [norm_smul, norm_inv, norm_pow, show ‖(4 : ℂ)‖ = 4 by norm_num]
  calc ((4 : ℝ) ^ Y.card)⁻¹ *
        ‖∑ P : Y → Fin 4, pauliOp hY P * O * pauliOp hY P‖
      ≤ ((4 : ℝ) ^ Y.card)⁻¹ *
        ∑ P : Y → Fin 4, ‖pauliOp hY P * O * pauliOp hY P‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hcard_pos.le)
    _ = ((4 : ℝ) ^ Y.card)⁻¹ * ∑ _P : Y → Fin 4, ‖O‖ := by
        refine congrArg (((4 : ℝ) ^ Y.card)⁻¹ * ·) (Finset.sum_congr rfl fun P _ => ?_)
        have hU := pauliOp_mem_unitary hY P
        rw [norm_mul_right_of_mem_unitary hU, norm_mul_left_of_mem_unitary hU]
    _ = ‖O‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_coe, nsmul_eq_mul]
        push_cast
        field_simp [hcard_pos.ne']

/-- Commutator approximation bound for `localProjector` (Appendix E, main.tex:L1005–1008):
if `‖[U, O]‖ ≤ M` for every unitary `U` supported outside `ball n i r`, then
`‖O - localProjector n i r O‖ ≤ M`. -/
theorem norm_sub_localProjector_le {n i r : ℕ} {O : QubitOp n} {M : ℝ}
    (hcomm : ∀ U : QubitOp n, U ∈ unitary (QubitOp n) →
      SupportedOn n (Lattice n \ ball n i r) U → ‖⁅U, O⁆‖ ≤ M) :
    ‖O - localProjector n i r O‖ ≤ M := by
  let Y : Finset ℕ := Lattice n \ ball n i r
  have hY : Y ⊆ Lattice n := Finset.sdiff_subset
  have hcard_pos : (0 : ℝ) < (4 : ℝ) ^ Y.card := by positivity
  have hcard_c : ((4 : ℂ) ^ Y.card) ≠ 0 := pow_ne_zero _ (by norm_num)
  have havg : localProjector n i r O =
      ((4 : ℂ) ^ Y.card)⁻¹ • ∑ P : Y → Fin 4, pauliOp hY P * O * pauliOp hY P :=
    (pauli_average_eq_conditionalExpectation (ball_subset_lattice n i r) O).symm
  have hO_avg : O = ((4 : ℂ) ^ Y.card)⁻¹ • ∑ _P : Y → Fin 4, O := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have hcast : ((4 ^ Y.card : ℕ) : ℂ) = (4 : ℂ) ^ Y.card := by push_cast; rfl
    rw [hcast, inv_mul_cancel₀ hcard_c, one_smul]
  have hdiff : O - localProjector n i r O =
      ((4 : ℂ) ^ Y.card)⁻¹ •
        ∑ P : Y → Fin 4, ⁅O, pauliOp hY P⁆ * pauliOp hY P := by
    calc O - localProjector n i r O
        = ((4 : ℂ) ^ Y.card)⁻¹ • (∑ _P : Y → Fin 4, O) -
            ((4 : ℂ) ^ Y.card)⁻¹ • ∑ P : Y → Fin 4, pauliOp hY P * O * pauliOp hY P := by
          rw [← hO_avg, havg]
      _ = ((4 : ℂ) ^ Y.card)⁻¹ •
            ∑ P : Y → Fin 4, (O - pauliOp hY P * O * pauliOp hY P) := by
          rw [← smul_sub, ← Finset.sum_sub_distrib]
      _ = ((4 : ℂ) ^ Y.card)⁻¹ •
            ∑ P : Y → Fin 4, ⁅O, pauliOp hY P⁆ * pauliOp hY P := by
          refine congrArg (((4 : ℂ) ^ Y.card)⁻¹ • ·) (Finset.sum_congr rfl fun P _ => ?_)
          rw [Ring.lie_def, sub_mul, mul_assoc O, pauliOp_mul_self, mul_one]
  rw [hdiff, norm_smul, norm_inv, norm_pow, show ‖(4 : ℂ)‖ = 4 by norm_num]
  calc ((4 : ℝ) ^ Y.card)⁻¹ *
        ‖∑ P : Y → Fin 4, ⁅O, pauliOp hY P⁆ * pauliOp hY P‖
      ≤ ((4 : ℝ) ^ Y.card)⁻¹ *
        ∑ P : Y → Fin 4, ‖⁅O, pauliOp hY P⁆ * pauliOp hY P‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hcard_pos.le)
    _ ≤ ((4 : ℝ) ^ Y.card)⁻¹ * ∑ _P : Y → Fin 4, M := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun P _ => ?_)
          (inv_nonneg.mpr hcard_pos.le)
        have hU := pauliOp_mem_unitary hY P
        rw [norm_mul_right_of_mem_unitary hU, lie_skew_op, norm_neg]
        exact hcomm _ hU (supportedOn_pauliOp hY P)
    _ = M := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_coe, nsmul_eq_mul]
        push_cast
        field_simp [hcard_pos.ne']

end LocalProjector

end Papers.arxiv_2404_02966
