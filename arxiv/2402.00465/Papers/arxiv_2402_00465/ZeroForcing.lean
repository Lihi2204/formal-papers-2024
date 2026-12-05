module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Milad Abolpour, MohammadJavad Salehi, Soheil Mohajer, Seyed Pooya Shariatpanahi, and Antti Tölli,
"Coded Multi-User Information Retrieval with a Multi-Antenna Helper Node", arXiv:2402.00465 (v1),
https://arxiv.org/abs/2402.00465v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2402_00465/README.md. -/

public import PaperLib.LinearAlgebra.LinearIndependent.GeneralPosition

import Mathlib.Algebra.Module.Submodule.Union

/-!
# Zero-Forcing Beamforming and Downlink Combining Invertibility

This module formalizes uplink receive zero-forcing (ZF) beamforming vectors, downlink transmit
ZF precoders, finite hyperplane avoidance over infinite fields, existence of ZF vectors from
general position of complex channel vectors, and Vandermonde-based downlink combining matrix
invertibility for Abolpour, Salehi, Mohajer, Shariatpanahi, and Tölli, *Coded Multi-User
Information Retrieval with a Multi-Antenna Helper Node* (`arXiv:2402.00465v1`), proved under
standard Lean axioms.

## Main declarations

* `IsZFReceiveVec`, `isZFReceiveVec_def`, `isZFReceiveVec_iff`,
  `IsZFReceiveVec.dotProduct_eq_zero`, `IsZFReceiveVec.dotProduct_ne_zero`:
  uplink receive zero-forcing predicate `v ⬝ᵥ h k = 0` on `U \ Q` and `v ⬝ᵥ h k ≠ 0` on `Q`.
* `IsZFTransmitVec`, `isZFTransmitVec_def`, `isZFTransmitVec_iff`,
  `isZFTransmitVec_iff_isZFReceiveVec_star`,
  `IsZFTransmitVec.dotProduct_eq_zero`, `IsZFTransmitVec.dotProduct_ne_zero`:
  downlink transmit zero-forcing predicate `star (h k) ⬝ᵥ w = 0` on `U \ Q` and
  `star (h k) ⬝ᵥ w ≠ 0` on `Q`, together with equivalence to receive ZF on conjugated channels.
* `exists_forall_linearMap_ne_zero`:
  finite hyperplane avoidance for linear functionals over an infinite field.
* `exists_zfReceiveVec_of_sdiff_card`, `exists_zfReceiveVec_of_inGeneralPosition`,
  `exists_zfTransmitVec_of_sdiff_card`, `exists_zfTransmitVec_of_inGeneralPosition`,
  `zfReceiveVec`, `zfReceiveVec_spec`, `zfTransmitVec`, `zfTransmitVec_spec`:
  existence and chosen witnesses of receive and transmit ZF vectors from
  `TauCeti.InGeneralPosition` under standard Lean axioms.
* `vandermondeChannel`, `vandermondeChannel_def`, `vandermondeChannel_apply`,
  `inGeneralPosition_vandermondeChannel`:
  canonical complex Vandermonde channel family in general position for arbitrary `K` and `L`.
* `dlCombiningCodebook`, `dlCombiningCodebook_def`, `dlCombiningCodebook_apply`,
  `isUnit_det_dlCombiningCodebook_complex`, `exists_dlCombiningVec_invertible`:
  deterministic real Vandermonde codebook whose `n × n` complex column matrices have unit
  determinant for every injective selection of `n` codewords.

## Source correspondence

* `main.tex` (`arXiv:2402.00465v1`):
  * Uplink receive ZF beamforming vector (Definition 2, lines 415–425): `IsZFReceiveVec`,
    `exists_zfReceiveVec_of_inGeneralPosition`, `zfReceiveVec`.
  * Downlink transmit ZF precoding vector (line 502): `IsZFTransmitVec`,
    `exists_zfTransmitVec_of_inGeneralPosition`, `zfTransmitVec`.
  * Downlink combining system invertibility (`\label{eq: y K A sys eq}`, lines 901–926):
    `dlCombiningCodebook`, `isUnit_det_dlCombiningCodebook_complex`,
    `exists_dlCombiningVec_invertible`.
* `ULDL_Example_MJ.tex` (`arXiv:2402.00465v1`):
  * Illustrative receive/transmit ZF vectors and invertible combining matrix
    (`\label{eq: exmp_eq}`, lines 23–33 and 101–117).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_00465

section ZFPredicates

variable {ι : Type*} {L : ℕ}

/-- A vector `v : Fin L → ℂ` is a receive zero-forcing (ZF) beamforming vector for `Q` within
`U` under channel family `h` if `v ⬝ᵥ h k = 0` for all `k ∈ U` outside `Q` and `v ⬝ᵥ h k ≠ 0`
for all `k ∈ Q`. -/
def IsZFReceiveVec (h : ι → Fin L → ℂ) (U Q : Finset ι) (v : Fin L → ℂ) : Prop :=
  (∀ k ∈ U, k ∉ Q → v ⬝ᵥ h k = 0) ∧ (∀ k ∈ Q, v ⬝ᵥ h k ≠ 0)

/-- Definitional expansion of `IsZFReceiveVec`. -/
theorem isZFReceiveVec_def (h : ι → Fin L → ℂ) (U Q : Finset ι) (v : Fin L → ℂ) :
    IsZFReceiveVec h U Q v =
      ((∀ k ∈ U, k ∉ Q → v ⬝ᵥ h k = 0) ∧ (∀ k ∈ Q, v ⬝ᵥ h k ≠ 0)) := by
  rfl

/-- Characterization of `IsZFReceiveVec` by its zero-forcing and non-vanishing conditions. -/
@[simp, grind =]
theorem isZFReceiveVec_iff {h : ι → Fin L → ℂ} {U Q : Finset ι} {v : Fin L → ℂ} :
    IsZFReceiveVec h U Q v ↔
      (∀ k ∈ U, k ∉ Q → v ⬝ᵥ h k = 0) ∧ (∀ k ∈ Q, v ⬝ᵥ h k ≠ 0) := by
  rfl

/-- A receive ZF vector is orthogonal to `h k` for every `k ∈ U` outside `Q`. -/
theorem IsZFReceiveVec.dotProduct_eq_zero {h : ι → Fin L → ℂ} {U Q : Finset ι} {v : Fin L → ℂ}
    (hv : IsZFReceiveVec h U Q v) {k : ι} (hkU : k ∈ U) (hkQ : k ∉ Q) : v ⬝ᵥ h k = 0 :=
  hv.1 k hkU hkQ

/-- A receive ZF vector has nonzero dot product with `h k` for every `k ∈ Q`. -/
theorem IsZFReceiveVec.dotProduct_ne_zero {h : ι → Fin L → ℂ} {U Q : Finset ι} {v : Fin L → ℂ}
    (hv : IsZFReceiveVec h U Q v) {k : ι} (hkQ : k ∈ Q) : v ⬝ᵥ h k ≠ 0 :=
  hv.2 k hkQ

/-- A vector `w : Fin L → ℂ` is a transmit zero-forcing (ZF) precoder for `Q` within `U` under
channel family `h` if `star (h k) ⬝ᵥ w = 0` for all `k ∈ U` outside `Q` and
`star (h k) ⬝ᵥ w ≠ 0` for all `k ∈ Q`. -/
def IsZFTransmitVec (h : ι → Fin L → ℂ) (U Q : Finset ι) (w : Fin L → ℂ) : Prop :=
  (∀ k ∈ U, k ∉ Q → star (h k) ⬝ᵥ w = 0) ∧ (∀ k ∈ Q, star (h k) ⬝ᵥ w ≠ 0)

/-- Definitional expansion of `IsZFTransmitVec`. -/
theorem isZFTransmitVec_def (h : ι → Fin L → ℂ) (U Q : Finset ι) (w : Fin L → ℂ) :
    IsZFTransmitVec h U Q w =
      ((∀ k ∈ U, k ∉ Q → star (h k) ⬝ᵥ w = 0) ∧ (∀ k ∈ Q, star (h k) ⬝ᵥ w ≠ 0)) := by
  rfl

/-- Characterization of `IsZFTransmitVec` by its zero-forcing and non-vanishing conditions. -/
@[simp, grind =]
theorem isZFTransmitVec_iff {h : ι → Fin L → ℂ} {U Q : Finset ι} {w : Fin L → ℂ} :
    IsZFTransmitVec h U Q w ↔
      (∀ k ∈ U, k ∉ Q → star (h k) ⬝ᵥ w = 0) ∧ (∀ k ∈ Q, star (h k) ⬝ᵥ w ≠ 0) := by
  rfl

/-- Transmit ZF for channel family `h` is equivalent to receive ZF for the entrywise conjugated
channel family `fun i j ↦ star (h i j)`. -/
theorem isZFTransmitVec_iff_isZFReceiveVec_star {h : ι → Fin L → ℂ} {U Q : Finset ι}
    {w : Fin L → ℂ} :
    IsZFTransmitVec h U Q w ↔ IsZFReceiveVec (fun i j ↦ star (h i j)) U Q w := by
  rw [isZFTransmitVec_iff, isZFReceiveVec_iff]
  simp_rw [dotProduct_comm w (fun j ↦ star (h _ j))]
  rfl

/-- A transmit ZF vector satisfies `star (h k) ⬝ᵥ w = 0` for every `k ∈ U` outside `Q`. -/
theorem IsZFTransmitVec.dotProduct_eq_zero {h : ι → Fin L → ℂ} {U Q : Finset ι} {w : Fin L → ℂ}
    (hw : IsZFTransmitVec h U Q w) {k : ι} (hkU : k ∈ U) (hkQ : k ∉ Q) :
    star (h k) ⬝ᵥ w = 0 :=
  hw.1 k hkU hkQ

/-- A transmit ZF vector satisfies `star (h k) ⬝ᵥ w ≠ 0` for every `k ∈ Q`. -/
theorem IsZFTransmitVec.dotProduct_ne_zero {h : ι → Fin L → ℂ} {U Q : Finset ι} {w : Fin L → ℂ}
    (hw : IsZFTransmitVec h U Q w) {k : ι} (hkQ : k ∈ Q) : star (h k) ⬝ᵥ w ≠ 0 :=
  hw.2 k hkQ

end ZFPredicates

section HyperplaneAvoidance

/-- Over an infinite field `K`, any finite collection `s` of nonzero `K`-linear functionals on a
`K`-module `S` admits a single vector `x : S` avoiding all of their kernels. -/
theorem exists_forall_linearMap_ne_zero {α K S : Type*} [Field K] [Infinite K]
    [AddCommGroup S] [Module K S] (φ : α → S →ₗ[K] K) (s : Finset α)
    (hφ : ∀ a ∈ s, φ a ≠ 0) : ∃ x : S, ∀ a ∈ s, φ a x ≠ 0 := by
  have hker : ∀ a : s, LinearMap.ker (φ a.1) ≠ ⊤ := fun a htop ↦
    hφ a.1 a.2 (LinearMap.ker_eq_top.mp htop)
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun a : s ↦ LinearMap.ker (φ a.1)) hker
  exact ⟨x, fun a ha h0 ↦ hx ⟨a, ha⟩ (LinearMap.mem_ker.mpr h0)⟩

end HyperplaneAvoidance

section ZFExistence

private def dotRightLinear {L : ℕ} (x : Fin L → ℂ) : (Fin L → ℂ) →ₗ[ℂ] ℂ where
  toFun v := v ⬝ᵥ x
  map_add' v₁ v₂ := add_dotProduct v₁ v₂ x
  map_smul' c v := smul_dotProduct c v x

private lemma dotProduct_coord_single {κ : Type*} {L : ℕ}
    (b : Module.Basis κ ℂ (Fin L → ℂ)) (k : κ) (y : Fin L → ℂ) :
    (fun j ↦ b.coord k (Pi.single j (1 : ℂ))) ⬝ᵥ y = b.coord k y := by
  classical
  have hy : y = ∑ j : Fin L, y j • Pi.single j (1 : ℂ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hy]
  rw [map_sum]
  simp only [dotProduct, map_smul, smul_eq_mul, mul_comm (y _)]

/-- If `h : ι → Fin L → ℂ` is in general position and `(U \ Q).card + 1 = L`, then there exists a
receive zero-forcing vector `v : Fin L → ℂ` for `Q` within `U`. -/
theorem exists_zfReceiveVec_of_sdiff_card {ι : Type*} [DecidableEq ι] {L : ℕ}
    {h : ι → Fin L → ℂ} (hGP : TauCeti.InGeneralPosition h) (U Q : Finset ι)
    (hsdiff : (U \ Q).card + 1 = L) :
    ∃ v : Fin L → ℂ, IsZFReceiveVec h U Q v := by
  classical
  let S : Submodule ℂ (Fin L → ℂ) := ⨅ r : ↑(U \ Q), LinearMap.ker (dotRightLinear (h r.1))
  let φ : ι → S →ₗ[ℂ] ℂ := fun q ↦ (dotRightLinear (h q)).domRestrict S
  have hφ : ∀ q ∈ Q, φ q ≠ 0 := by
    intro q hq hzero
    have hqNotMem : q ∉ U \ Q := Finset.notMem_sdiff_of_mem_right hq
    have hcard : (insert q (U \ Q)).card = L := by
      rw [Finset.card_insert_of_notMem hqNotMem, hsdiff]
    let b := hGP.basisOfCardEq (insert q (U \ Q)) hcard
    let qIdx : ↑(insert q (U \ Q)) := ⟨q, Finset.mem_insert_self q (U \ Q)⟩
    let u : Fin L → ℂ := fun j ↦ b.coord qIdx (Pi.single j (1 : ℂ))
    have hu_dot (y : Fin L → ℂ) : u ⬝ᵥ y = b.coord qIdx y :=
      dotProduct_coord_single b qIdx y
    have huS : u ∈ S := by
      rw [Submodule.mem_iInf]
      intro r
      rw [LinearMap.mem_ker]
      let rIdx : ↑(insert q (U \ Q)) := ⟨r.1, Finset.mem_insert_of_mem r.2⟩
      have hrq : rIdx ≠ qIdx := fun heq ↦ by
        have hval : r.1 = q := congrArg Subtype.val heq
        exact hqNotMem (hval ▸ r.2)
      have hb_r : h r.1 = b rIdx := (hGP.basisOfCardEq_apply (insert q (U \ Q)) hcard rIdx).symm
      change u ⬝ᵥ h r.1 = 0
      rw [hu_dot, hb_r, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne hrq.symm]
    have hb_q : h q = b qIdx := (hGP.basisOfCardEq_apply (insert q (U \ Q)) hcard qIdx).symm
    have h1 : φ q ⟨u, huS⟩ = 1 := by
      change u ⬝ᵥ h q = 1
      rw [hu_dot, hb_q, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
    have h0 : φ q ⟨u, huS⟩ = 0 := by simp [hzero]
    exact one_ne_zero (h1.symm.trans h0)
  obtain ⟨⟨v, hvS⟩, hvQ⟩ := exists_forall_linearMap_ne_zero φ Q hφ
  refine ⟨v, fun k hkU hkQ ↦ ?_, fun q hq ↦ hvQ q hq⟩
  rw [Submodule.mem_iInf] at hvS
  exact LinearMap.mem_ker.mp (hvS ⟨k, Finset.mem_sdiff.mpr ⟨hkU, hkQ⟩⟩)

/-- If `h : ι → Fin L → ℂ` is in general position, `Q ⊆ U`, `U.card = t + L`, and
`Q.card = t + 1`, then there exists a receive zero-forcing vector `v : Fin L → ℂ` for `Q`
within `U`. -/
theorem exists_zfReceiveVec_of_inGeneralPosition {ι : Type*} {t L : ℕ} {h : ι → Fin L → ℂ}
    (hGP : TauCeti.InGeneralPosition h) (U Q : Finset ι)
    (hQU : Q ⊆ U) (hU : U.card = t + L) (hQ : Q.card = t + 1) :
    ∃ v : Fin L → ℂ, IsZFReceiveVec h U Q v := by
  classical
  refine exists_zfReceiveVec_of_sdiff_card hGP U Q ?_
  have hle : Q.card ≤ U.card := Finset.card_le_card hQU
  rw [Finset.card_sdiff_of_subset hQU, hU, hQ]
  omega

/-- If `h : ι → Fin L → ℂ` is in general position and `(U \ Q).card + 1 = L`, then there exists a
transmit zero-forcing precoder `w : Fin L → ℂ` for `Q` within `U`. -/
theorem exists_zfTransmitVec_of_sdiff_card {ι : Type*} [DecidableEq ι] {L : ℕ}
    {h : ι → Fin L → ℂ} (hGP : TauCeti.InGeneralPosition h) (U Q : Finset ι)
    (hsdiff : (U \ Q).card + 1 = L) :
    ∃ w : Fin L → ℂ, IsZFTransmitVec h U Q w := by
  obtain ⟨w, hw⟩ := exists_zfReceiveVec_of_sdiff_card (hGP.map (starRingEnd ℂ)) U Q hsdiff
  exact ⟨w, isZFTransmitVec_iff_isZFReceiveVec_star.mpr hw⟩

/-- If `h : ι → Fin L → ℂ` is in general position, `Q ⊆ U`, `U.card = t + L`, and
`Q.card = t + 1`, then there exists a transmit zero-forcing precoder `w : Fin L → ℂ` for `Q`
within `U`. -/
theorem exists_zfTransmitVec_of_inGeneralPosition {ι : Type*} {t L : ℕ} {h : ι → Fin L → ℂ}
    (hGP : TauCeti.InGeneralPosition h) (U Q : Finset ι)
    (hQU : Q ⊆ U) (hU : U.card = t + L) (hQ : Q.card = t + 1) :
    ∃ w : Fin L → ℂ, IsZFTransmitVec h U Q w := by
  obtain ⟨w, hw⟩ :=
    exists_zfReceiveVec_of_inGeneralPosition (hGP.map (starRingEnd ℂ)) U Q hQU hU hQ
  exact ⟨w, isZFTransmitVec_iff_isZFReceiveVec_star.mpr hw⟩

/-- Chosen receive zero-forcing vector for `Q` within `U` under general position of `h`. -/
noncomputable def zfReceiveVec {ι : Type*} {t L : ℕ} {h : ι → Fin L → ℂ}
    (hGP : TauCeti.InGeneralPosition h) (U Q : Finset ι)
    (hQU : Q ⊆ U) (hU : U.card = t + L) (hQ : Q.card = t + 1) : Fin L → ℂ :=
  (exists_zfReceiveVec_of_inGeneralPosition hGP U Q hQU hU hQ).choose

/-- Specification of `zfReceiveVec`: the chosen vector satisfies `IsZFReceiveVec h U Q`. -/
theorem zfReceiveVec_spec {ι : Type*} {t L : ℕ} {h : ι → Fin L → ℂ}
    (hGP : TauCeti.InGeneralPosition h) (U Q : Finset ι)
    (hQU : Q ⊆ U) (hU : U.card = t + L) (hQ : Q.card = t + 1) :
    IsZFReceiveVec h U Q (zfReceiveVec hGP U Q hQU hU hQ) :=
  (exists_zfReceiveVec_of_inGeneralPosition hGP U Q hQU hU hQ).choose_spec

/-- Chosen transmit zero-forcing precoder for `Q` within `U` under general position of `h`. -/
noncomputable def zfTransmitVec {ι : Type*} {t L : ℕ} {h : ι → Fin L → ℂ}
    (hGP : TauCeti.InGeneralPosition h) (U Q : Finset ι)
    (hQU : Q ⊆ U) (hU : U.card = t + L) (hQ : Q.card = t + 1) : Fin L → ℂ :=
  (exists_zfTransmitVec_of_inGeneralPosition hGP U Q hQU hU hQ).choose

/-- Specification of `zfTransmitVec`: the chosen vector satisfies `IsZFTransmitVec h U Q`. -/
theorem zfTransmitVec_spec {ι : Type*} {t L : ℕ} {h : ι → Fin L → ℂ}
    (hGP : TauCeti.InGeneralPosition h) (U Q : Finset ι)
    (hQU : Q ⊆ U) (hU : U.card = t + L) (hQ : Q.card = t + 1) :
    IsZFTransmitVec h U Q (zfTransmitVec hGP U Q hQU hU hQ) :=
  (exists_zfTransmitVec_of_inGeneralPosition hGP U Q hQU hU hQ).choose_spec

end ZFExistence

section DLCombining

/-- Deterministic real Vandermonde downlink combining codebook indexed by `ι`: the `j`-th entry
of the vector assigned to `i : ι` is `((Fintype.equivFin ι i : ℕ) : ℝ) ^ (j : ℕ)`. -/
noncomputable def dlCombiningCodebook {ι : Type*} [Fintype ι] (n : ℕ) (i : ι) (j : Fin n) : ℝ :=
  ((Fintype.equivFin ι i : ℕ) : ℝ) ^ (j : ℕ)

/-- Explicit function formula for `dlCombiningCodebook`. -/
theorem dlCombiningCodebook_def {ι : Type*} [Fintype ι] (n : ℕ) :
    dlCombiningCodebook (ι := ι) n =
      fun (i : ι) (j : Fin n) ↦ ((Fintype.equivFin ι i : ℕ) : ℝ) ^ (j : ℕ) := by
  rfl

/-- Pointwise evaluation of `dlCombiningCodebook`. -/
@[simp, grind =]
theorem dlCombiningCodebook_apply {ι : Type*} [Fintype ι] (n : ℕ) (i : ι) (j : Fin n) :
    dlCombiningCodebook n i j = ((Fintype.equivFin ι i : ℕ) : ℝ) ^ (j : ℕ) := by
  rfl

/-- For any injective selection `s : Fin n → ι`, the `n × n` complex column matrix with entries
`(dlCombiningCodebook n (s i) j : ℂ)` has a unit determinant. -/
theorem isUnit_det_dlCombiningCodebook_complex {ι : Type*} [Fintype ι] {n : ℕ}
    {s : Fin n → ι} (hs : Function.Injective s) :
    IsUnit ((Matrix.of fun j i ↦ (dlCombiningCodebook n (s i) j : ℂ)).det) := by
  let v : Fin n → ℝ := fun i ↦ ((Fintype.equivFin ι (s i) : ℕ) : ℝ)
  have hv : Function.Injective v :=
    Nat.cast_injective.comp (Fin.val_injective.comp ((Fintype.equivFin ι).injective.comp hs))
  have hdetR : (Matrix.vandermonde v).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hv
  have hmat :
      (Matrix.of fun j i ↦ (dlCombiningCodebook n (s i) j : ℂ)) =
        Matrix.transpose (Complex.ofRealHom.mapMatrix (Matrix.vandermonde v)) := by
    ext j i
    simp [dlCombiningCodebook_apply, v]
  rw [hmat, Matrix.det_transpose, ← RingHom.map_det]
  exact isUnit_iff_ne_zero.mpr ((map_ne_zero Complex.ofRealHom).mpr hdetR)

/-- For any finite index type `ι` and `n : ℕ`, there exists a real vector family `a : ι → Fin n → ℝ`
such that for every injective `s : Fin n → ι`, the `n × n` complex column matrix
`Matrix.of fun j i ↦ (a (s i) j : ℂ)` has a unit determinant. -/
theorem exists_dlCombiningVec_invertible (ι : Type*) [Finite ι] (n : ℕ) :
    ∃ a : ι → Fin n → ℝ, ∀ (s : Fin n → ι), Function.Injective s →
      IsUnit ((Matrix.of fun j i ↦ (a (s i) j : ℂ)).det) := by
  have := Fintype.ofFinite ι
  exact ⟨dlCombiningCodebook n, fun _ hs ↦ isUnit_det_dlCombiningCodebook_complex hs⟩

end DLCombining

section VandermondeChannel

/-- Canonical complex Vandermonde channel family for `K` users and `L` BS antennas: user `k` has
channel vector `j ↦ ((k : ℕ) + 1 : ℂ) ^ (j : ℕ)`. -/
def vandermondeChannel (K L : ℕ) (k : Fin K) : Fin L → ℂ :=
  TauCeti.vandermondeVec L ((k : ℕ) + 1 : ℂ)

/-- Explicit function formula for `vandermondeChannel`. -/
theorem vandermondeChannel_def (K L : ℕ) :
    vandermondeChannel K L = fun (k : Fin K) ↦ TauCeti.vandermondeVec L ((k : ℕ) + 1 : ℂ) := by
  rfl

/-- Pointwise evaluation of `vandermondeChannel`. -/
@[simp, grind =]
theorem vandermondeChannel_apply (K L : ℕ) (k : Fin K) (j : Fin L) :
    vandermondeChannel K L k j = ((k : ℕ) + 1 : ℂ) ^ (j : ℕ) := by
  rw [vandermondeChannel, TauCeti.vandermondeVec_apply]

/-- For any `K` and `L`, `vandermondeChannel K L` is in general position over `ℂ`. -/
theorem inGeneralPosition_vandermondeChannel (K L : ℕ) :
    TauCeti.InGeneralPosition (vandermondeChannel K L) := by
  refine TauCeti.inGeneralPosition_vandermondeVec fun a b hab ↦ ?_
  have hcast : ((a : ℕ) : ℂ) = ((b : ℕ) : ℂ) := add_right_cancel hab
  exact Fin.ext (Nat.cast_injective hcast)

end VandermondeChannel

end Papers.arxiv_2402_00465
