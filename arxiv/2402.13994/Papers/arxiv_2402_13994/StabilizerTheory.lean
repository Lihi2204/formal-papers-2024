module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milo Moses, Jacek Horecki, Konrad Deka, Jan
   Tulowiecki, "Clifford circuits over non-cyclic abelian groups", arXiv:2402.13994,
   https://arxiv.org/abs/2402.13994. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2402_13994.Defs
public import Papers.arxiv_2402_13994.PauliClifford

import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stabilizer Formalism over Finite Abelian Groups

This module develops the exact quantum stabilizer formalism over an arbitrary finite abelian
group $G$, establishing the uniqueness of stabilizer states, the exact Born-rule computational
measurement distribution (via `Cslib.Quantum.measureProb`), stabilizer updates under Clifford
conjugation, and intermediate projective measurements of arbitrary finite-order Pauli operators
(Bermejo-Vega–Van den Nest, cited at `main.tex:395` in `arXiv:2402.13994`).

## Main definitions

- `pauliXProj`, `pauliZProj`, `pauliPhase`, `pauliCommPhase`: canonical normal-form projections
  and Weyl commutation phase on `pauliGroup G`.
- `IsStabilizerSubgroup`: abelian Pauli subgroup of order $|G|$ containing no nontrivial global
  phases.
- `stabilizerProj`: orthogonal projector $|G|^{-1} \sum_{M \in S} M$ onto the stabilizer state.
- `ketOneStabilizer`: the stabilizer subgroup $\{ Z_\chi \mid \chi \in \widehat{G} \}$ of
  $\ket{1}$.
- `conjSubgroup`: Clifford conjugation $U S U^{-1}$ of a stabilizer subgroup.
- `pauliSpectralProj`: spectral projector onto the $\zeta$-eigenspace of a finite-order Pauli
  operator $Q$.

## Main results

- `exists_unique_stabilizer_state`: every stabilizer subgroup fixes a unique unit vector up to
  global phase.
- `stabilizer_measureProb_eq`: exact computational-basis Born-rule probability
  `Cslib.Quantum.measureProb ψ {g}` in terms of the diagonal kernel and shift image of $S$.
- `stabilizer_ket_one`, `stabilizer_clifford_conj`: initial state and unitary Clifford update.
- `stabilizer_pauli_measurement_update`: exact outcome probabilities and post-measurement
  stabilizer subgroup update for intermediate projective Pauli measurements.

## References

- Milo Moses, Jacek Horecki, Konrad Deka, and Jan Tułowiecki,
  *Clifford circuits over non-cyclic abelian groups*, `arXiv:2402.13994`, Section 3.
- J. Bermejo-Vega and M. Van den Nest, *Classical simulations of Abelian-group normalizer
  circuits with intermediate measurements*, Quantum Inf. Comput. 14 (2014), 181–216.
-/

public section

namespace Papers.arxiv_2402_13994

open scoped ComplexOrder InnerProductSpace
open Cslib.Quantum

/-! ### Pauli normal-form projections and Weyl commutation phase -/

/-- The scalar phase $\omega$ in the unique normal form $M = \omega X_g Z_\chi$ of a Pauli
operator $M \in \mathrm{Pauli}(G)$. -/
public noncomputable def pauliPhase {G : Type*} [CommGroup G] [Fintype G]
    (M : pauliGroup G) : Circle :=
  (mem_pauliGroup_iff.mp M.2).choose

/-- The shift component $g \in G$ in the unique normal form $M = \omega X_g Z_\chi$. -/
public noncomputable def pauliXPart {G : Type*} [CommGroup G] [Fintype G]
    (M : pauliGroup G) : G :=
  (mem_pauliGroup_iff.mp M.2).choose_spec.choose

/-- The character component $\chi \in \widehat{G}$ in the unique normal form
$M = \omega X_g Z_\chi$. -/
public noncomputable def pauliZPart {G : Type*} [CommGroup G] [Fintype G]
    (M : pauliGroup G) : Char G :=
  (mem_pauliGroup_iff.mp M.2).choose_spec.choose_spec.choose

/-- Canonical normal-form decomposition of any element of `pauliGroup G`. -/
public theorem pauli_decomp {G : Type*} [CommGroup G] [Fintype G] (M : pauliGroup G) :
    M.1 = phaseOp (pauliPhase M) * pauliX (pauliXPart M) * pauliZ (pauliZPart M) :=
  (mem_pauliGroup_iff.mp M.2).choose_spec.choose_spec.choose_spec

/-- Extracting normal-form components from an explicit factorization. -/
public theorem pauli_parts_eq {G : Type*} [CommGroup G] [Fintype G] {M : pauliGroup G}
    {ω : Circle} {g : G} {χ : Char G} (h : M.1 = phaseOp ω * pauliX g * pauliZ χ) :
    pauliPhase M = ω ∧ pauliXPart M = g ∧ pauliZPart M = χ :=
  pauli_normal_form_unique ((pauli_decomp M).symm.trans h)

/-- Helper: multiplication of two Pauli normal forms. -/
private theorem pauli_mul_normal {G : Type*} [CommGroup G] [Fintype G]
    (ω₁ ω₂ : Circle) (g₁ g₂ : G) (χ₁ χ₂ : Char G) :
    (phaseOp ω₁ * pauliX g₁ * pauliZ χ₁) * (phaseOp ω₂ * pauliX g₂ * pauliZ χ₂) =
      phaseOp (ω₁ * ω₂ * charCircle χ₁ g₂) * pauliX (g₁ * g₂) * pauliZ (χ₁ * χ₂) := by
  have h1 : pauliZ χ₁ * phaseOp ω₂ = phaseOp ω₂ * pauliZ χ₁ := (phaseOp_comm ω₂ _).symm
  have h2 : pauliX g₁ * phaseOp ω₂ = phaseOp ω₂ * pauliX g₁ := (phaseOp_comm ω₂ _).symm
  have h3 : pauliX g₁ * phaseOp (charCircle χ₁ g₂) = phaseOp (charCircle χ₁ g₂) * pauliX g₁ :=
    (phaseOp_comm _ _).symm
  calc (phaseOp ω₁ * pauliX g₁ * pauliZ χ₁) * (phaseOp ω₂ * pauliX g₂ * pauliZ χ₂)
      = phaseOp ω₁ * pauliX g₁ * (pauliZ χ₁ * phaseOp ω₂) * pauliX g₂ * pauliZ χ₂ := by
        simp only [mul_assoc]
    _ = phaseOp ω₁ * (pauliX g₁ * phaseOp ω₂) * (pauliZ χ₁ * pauliX g₂) * pauliZ χ₂ := by
        rw [h1]; simp only [mul_assoc]
    _ = phaseOp ω₁ * phaseOp ω₂ * (pauliX g₁ * phaseOp (charCircle χ₁ g₂)) *
          pauliX g₂ * pauliZ χ₁ * pauliZ χ₂ := by
        rw [h2, pauliZ_mul_pauliX]; simp only [mul_assoc]
    _ = phaseOp (ω₁ * ω₂ * charCircle χ₁ g₂) * pauliX (g₁ * g₂) * pauliZ (χ₁ * χ₂) := by
        rw [h3]
        simp only [mul_assoc, pauliZ_mul]
        simp only [← mul_assoc, phaseOp_mul]
        rw [mul_assoc (phaseOp _), pauliX_mul]

/-- The group homomorphism $\pi_X : \mathrm{Pauli}(G) \to G$ sending $\omega X_g Z_\chi \mapsto g$.
-/
public noncomputable def pauliXProj (G : Type*) [CommGroup G] [Fintype G] :
    pauliGroup G →* G where
  toFun := pauliXPart
  map_one' := (pauli_parts_eq (M := (1 : pauliGroup G)) (ω := 1) (g := 1) (χ := 1) (by simp)).2.1
  map_mul' A B := by
    have hmul : (A * B).1 =
        phaseOp (pauliPhase A * pauliPhase B * charCircle (pauliZPart A) (pauliXPart B)) *
        pauliX (pauliXPart A * pauliXPart B) * pauliZ (pauliZPart A * pauliZPart B) := by
      change A.1 * B.1 = _
      rw [pauli_decomp A, pauli_decomp B, pauli_mul_normal]
    exact (pauli_parts_eq hmul).2.1

/-- `pauliXProj G M` equals `pauliXPart M`. -/
public theorem pauliXProj_apply {G : Type*} [CommGroup G] [Fintype G] (M : pauliGroup G) :
    pauliXProj G M = pauliXPart M := by rfl

/-- The group homomorphism $\pi_Z : \mathrm{Pauli}(G) \to \widehat{G}$ sending
$\omega X_g Z_\chi \mapsto \chi$. -/
public noncomputable def pauliZProj (G : Type*) [CommGroup G] [Fintype G] :
    pauliGroup G →* Char G where
  toFun := pauliZPart
  map_one' := (pauli_parts_eq (M := (1 : pauliGroup G)) (ω := 1) (g := 1) (χ := 1) (by simp)).2.2
  map_mul' A B := by
    have hmul : (A * B).1 =
        phaseOp (pauliPhase A * pauliPhase B * charCircle (pauliZPart A) (pauliXPart B)) *
        pauliX (pauliXPart A * pauliXPart B) * pauliZ (pauliZPart A * pauliZPart B) := by
      change A.1 * B.1 = _
      rw [pauli_decomp A, pauli_decomp B, pauli_mul_normal]
    exact (pauli_parts_eq hmul).2.2

/-- The scalar commutation phase $\eta(A, B) \in U(1)$ satisfying $A B = \eta(A, B)\, B A$. -/
public noncomputable def pauliCommPhase {G : Type*} [CommGroup G] [Fintype G]
    (A B : pauliGroup G) : Circle :=
  charCircle (pauliZProj G A) (pauliXProj G B) *
    (charCircle (pauliZProj G B) (pauliXProj G A))⁻¹

/-- Commutation relation $A B = \eta(A, B) B A$ for any two Pauli operators. -/
public theorem pauli_mul_comm_phase {G : Type*} [CommGroup G] [Fintype G]
    (A B : pauliGroup G) :
    A.1 * B.1 = phaseOp (pauliCommPhase A B) * (B.1 * A.1) := by
  rw [pauli_decomp A, pauli_decomp B, pauli_mul_normal, pauli_mul_normal]
  simp only [← mul_assoc, phaseOp_mul]
  have h1 : pauliXPart A * pauliXPart B = pauliXPart B * pauliXPart A := mul_comm _ _
  have h2 : pauliZPart A * pauliZPart B = pauliZPart B * pauliZPart A := mul_comm _ _
  rw [h1, h2]
  congr 3
  dsimp only [pauliCommPhase, pauliXProj, pauliZProj]
  have hcomm_circle : ∀ a b c d : Circle, a * b * c = c * d⁻¹ * b * a * d := fun a b c d ↦ by
    calc a * b * c = c * (a * b) := mul_comm _ _
      _ = c * ((d⁻¹ * d) * (b * a)) := by rw [inv_mul_cancel, one_mul, mul_comm a b]
      _ = c * d⁻¹ * b * a * d := by ac_rfl
  exact hcomm_circle _ _ _ _

/-- For fixed $A \in \mathrm{Pauli}(G)$, $B \mapsto \eta(A, B)$ is a group homomorphism
$\mathrm{Pauli}(G) \to U(1)$. -/
public noncomputable def pauliCommHom {G : Type*} [CommGroup G] [Fintype G]
    (A : pauliGroup G) : pauliGroup G →* Circle where
  toFun B := pauliCommPhase A B
  map_one' := by
    apply Subtype.ext
    simp [pauliCommPhase, coe_charCircle]
  map_mul' B₁ B₂ := by
    apply Subtype.ext
    simp only [pauliCommPhase, map_mul, Circle.coe_mul, Circle.coe_inv_eq_conj,
      coe_charCircle, Units.val_mul, MonoidHom.mul_apply, map_mul]
    ring

/-- Two Pauli operators commute iff their commutation phase is $1$. -/
public theorem pauli_comm_iff_phase_eq_one {G : Type*} [CommGroup G] [Fintype G]
    (A B : pauliGroup G) :
    A.1 * B.1 = B.1 * A.1 ↔ pauliCommPhase A B = 1 := by
  classical
  constructor
  · intro h
    have h1 := (pauli_mul_comm_phase A B).symm.trans h
    have h2 : phaseOp (pauliCommPhase A B) * (B.1 * A.1) = phaseOp 1 * (B.1 * A.1) := by
      simpa using h1
    have h3 : phaseOp (pauliCommPhase A B) = (phaseOp 1 : UnitaryOp G) := mul_right_cancel h2
    have h4 := congrArg (fun U : UnitaryOp G ↦
      ((U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket (1 : G))).ofLp 1) h3
    simp only [phaseOp_apply_ofLp, ket_apply, ↓reduceIte, mul_one, Circle.coe_one] at h4
    exact Subtype.ext h4
  · intro h
    rw [pauli_mul_comm_phase, h, phaseOp_one, one_mul]

/-! ### Character sum and finite-subgroup-of-$U(1)$ helpers -/

/-- Orthogonality sum for any homomorphism from a finite group into `ℂˣ`. -/
private theorem sum_hom_units_eq_ite {K : Type*} [Group K] [Fintype K]
    (f : K →* ℂˣ) [Decidable (∀ k : K, f k = 1)] :
    ∑ k : K, (f k : ℂ) = if (∀ k : K, f k = 1) then (Fintype.card K : ℂ) else 0 := by
  by_cases hall : ∀ k : K, f k = 1
  · simp [hall]
  · simp only [hall, ↓reduceIte]
    push Not at hall
    obtain ⟨k₀, hk₀⟩ := hall
    have hne : (f k₀ : ℂ) ≠ 1 := fun h ↦ hk₀ (Units.ext h)
    have hshift : (f k₀ : ℂ) * ∑ k : K, (f k : ℂ) = ∑ k : K, (f k : ℂ) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft k₀) _ _ fun k ↦ ?_
      simp [map_mul]
    have hsub : ((f k₀ : ℂ) - 1) * ∑ k : K, (f k : ℂ) = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

/-- If every element of a finite subgroup $C \le U(1)$ satisfies $x^k = 1$ with $k > 0$, then
$|C| \le k$. -/
private theorem card_le_of_pow_eq_one_circle (C : Subgroup Circle) [Fintype C]
    {k : ℕ} (hk : 0 < k) (hpow : ∀ x ∈ C, x ^ k = 1) :
    Fintype.card C ≤ k := by
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩
  let f : C → rootsOfUnity k ℂ := fun x ↦
    ⟨Units.mk0 (x.1 : ℂ) (Circle.coe_ne_zero x.1), by
      rw [mem_rootsOfUnity]
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
      have hx := hpow x.1 x.2
      rw [← Circle.coe_pow, hx, Circle.coe_one]⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    have h1 := congrArg (fun u : rootsOfUnity k ℂ ↦ (u.1 : ℂ)) hxy
    exact Subtype.ext (Subtype.ext h1)
  have hfin : Finite (rootsOfUnity k ℂ) :=
    Nat.finite_of_card_ne_zero (by rw [Complex.card_rootsOfUnity]; exact hk.ne')
  have hle : Nat.card C ≤ Nat.card (rootsOfUnity k ℂ) := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_eq_fintype_card, Complex.card_rootsOfUnity] at hle
  exact hle

/-- If every element of a finite subgroup $C \le U(1)$ satisfies $x^r = 1$, then $|C| \mid r$. -/
private theorem card_dvd_of_pow_eq_one_circle (C : Subgroup Circle) [Fintype C]
    {r : ℕ} (hpow : ∀ x ∈ C, x ^ r = 1) :
    Fintype.card C ∣ r := by
  have hm_pos : 0 < Fintype.card C := Fintype.card_pos
  have hrem_lt : r % Fintype.card C < Fintype.card C := Nat.mod_lt r hm_pos
  by_contra hndvd
  have hrem_pos : 0 < r % Fintype.card C :=
    Nat.pos_of_ne_zero (fun h ↦ hndvd (Nat.dvd_of_mod_eq_zero h))
  have hpow_rem : ∀ x ∈ C, x ^ (r % Fintype.card C) = 1 := by
    intro x hx
    have hxm : x ^ Fintype.card C = 1 := by
      have h1 : (⟨x, hx⟩ : C) ^ Fintype.card C = 1 := pow_card_eq_one (x := (⟨x, hx⟩ : C))
      exact congrArg Subtype.val h1
    have hdiv : r = Fintype.card C * (r / Fintype.card C) + r % Fintype.card C :=
      (Nat.div_add_mod r (Fintype.card C)).symm
    have hxr := hpow x hx
    rw [hdiv, pow_add, pow_mul, hxm, one_pow, one_mul] at hxr
    exact hxr
  have hle := card_le_of_pow_eq_one_circle C hrem_pos hpow_rem
  omega

/-- Inner product of a computational basis vector `ket g` with any vector `ψ`. -/
private theorem inner_ket_left {G : Type*} [Fintype G] [DecidableEq G]
    (g : G) (ψ : EuclideanSpace ℂ G) :
    ⟪ket g, ψ⟫_ℂ = ψ.ofLp g := by
  rw [PiLp.inner_apply, Finset.sum_eq_single g]
  · simp [ket_apply]
  · intro h _ hg; simp [ket_apply, hg]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Diagonal matrix element of a Pauli operator in the computational basis. -/
private theorem inner_ket_pauli_ket {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (ω : Circle) (x : G) (χ : Char G) (g : G) :
    ⟪ket g, ((phaseOp ω * pauliX x * pauliZ χ : UnitaryOp G) :
      EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket g)⟫_ℂ =
      if x = 1 then (ω : ℂ) * (χ g : ℂ) else 0 := by
  rw [inner_ket_left, unitaryOp_mul_apply, unitaryOp_mul_apply, pauliZ_ket, map_smul, pauliX_ket,
    map_smul, phaseOp_apply, smul_smul, PiLp.smul_apply, smul_eq_mul, ket_apply]
  by_cases hx : x = 1
  · subst hx; simp [mul_comm]
  · have hne : g ≠ x * g :=
      fun h ↦ hx (by simpa using (mul_right_cancel (h.symm.trans (one_mul g).symm)))
    simp [hx, hne]

/-! ### Stabilizer subgroups and stabilizer projectors -/

/-- A stabilizer subgroup over a finite abelian group $G$ is an abelian subgroup
$S \le \mathrm{Pauli}(G)$ of order $|G|$ containing no nontrivial scalar phase operators. -/
public structure IsStabilizerSubgroup {G : Type*} [CommGroup G] [Fintype G]
    (S : Subgroup (UnitaryOp G)) : Prop where
  le_pauli : S ≤ pauliGroup G
  comm : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A
  phase_eq_one : ∀ ω : Circle, phaseOp ω ∈ S → ω = 1
  card_eq : Nat.card S = Fintype.card G

/-- Every stabilizer subgroup is finite. -/
public theorem IsStabilizerSubgroup.finite {G : Type*} [CommGroup G] [Fintype G]
    {S : Subgroup (UnitaryOp G)} (hS : IsStabilizerSubgroup S) : Finite S :=
  Nat.finite_of_card_ne_zero (by rw [hS.card_eq]; exact Fintype.card_ne_zero)

/-- Any subgroup of `pauliGroup G` containing no nontrivial phases is finite (since it injects
into `G × Char G`). -/
private theorem finite_of_le_pauli_phase_eq_one {G : Type*} [CommGroup G] [Fintype G]
    {T : Subgroup (UnitaryOp G)} (hle : T ≤ pauliGroup G)
    (hph : ∀ ω : Circle, phaseOp ω ∈ T → ω = 1) : Finite T := by
  let f : T → G × Char G := fun M ↦
    (pauliXProj G ⟨M.1, hle M.2⟩, pauliZProj G ⟨M.1, hle M.2⟩)
  have hinj : Function.Injective f := by
    intro A B hAB
    let Ap : pauliGroup G := ⟨A.1, hle A.2⟩
    let Bp : pauliGroup G := ⟨B.1, hle B.2⟩
    have hx : pauliXPart Ap = pauliXPart Bp := congrArg Prod.fst hAB
    have hz : pauliZPart Ap = pauliZPart Bp := congrArg Prod.snd hAB
    have hA : A.1 = phaseOp (pauliPhase Ap) * pauliX (pauliXPart Ap) * pauliZ (pauliZPart Ap) :=
      pauli_decomp Ap
    have hB : B.1 = phaseOp (pauliPhase Bp) * pauliX (pauliXPart Bp) * pauliZ (pauliZPart Bp) :=
      pauli_decomp Bp
    have hquot : A.1 * B.1⁻¹ = phaseOp (pauliPhase Ap * (pauliPhase Bp)⁻¹) := by
      have hAB' : A.1 = phaseOp (pauliPhase Ap * (pauliPhase Bp)⁻¹) * B.1 := by
        rw [hA, hB, hx, hz]
        simp only [← mul_assoc, phaseOp_mul]
        congr 3
        group
      calc A.1 * B.1⁻¹ = phaseOp (pauliPhase Ap * (pauliPhase Bp)⁻¹) * B.1 * B.1⁻¹ := by
            rw [← hAB']
        _ = phaseOp (pauliPhase Ap * (pauliPhase Bp)⁻¹) := by
            rw [mul_assoc, mul_inv_cancel, mul_one]
    have hmem : phaseOp (pauliPhase Ap * (pauliPhase Bp)⁻¹) ∈ T := by
      rw [← hquot]; exact T.mul_mem A.2 (T.inv_mem B.2)
    have h1 : pauliPhase Ap * (pauliPhase Bp)⁻¹ = 1 := hph _ hmem
    have hω : pauliPhase Ap = pauliPhase Bp := eq_of_mul_inv_eq_one h1
    apply Subtype.ext
    rw [hA, hB, hω, hx, hz]
  exact Finite.of_injective f hinj

/-- The group-average operator $|T|^{-1} \sum_{M \in T} M$ for a finite subgroup
$T \le \mathrm{U}(\mathbb{C}[G])$. -/
public noncomputable def groupAvgProj {G : Type*} [Fintype G]
    (T : Subgroup (UnitaryOp G)) [Fintype T] :
    EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G :=
  ((Fintype.card T : ℂ)⁻¹) •
    ∑ M : T, (M.1 : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)

/-- For a stabilizer subgroup $S$, `stabilizerProj S` is the orthogonal projector
$|G|^{-1} \sum_{M \in S} M$. -/
public noncomputable def stabilizerProj {G : Type*} [Fintype G]
    (S : Subgroup (UnitaryOp G)) [Fintype S] :
    EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G :=
  groupAvgProj S

/-- Left multiplication by any $M \in T$ fixes `groupAvgProj T`. -/
private theorem mul_groupAvgProj_of_mem {G : Type*} [Fintype G]
    (T : Subgroup (UnitaryOp G)) [Fintype T] {M : UnitaryOp G} (hM : M ∈ T)
    (ψ : EuclideanSpace ℂ G) :
    (M : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (groupAvgProj T ψ) =
      groupAvgProj T ψ := by
  simp only [groupAvgProj, smul_apply, FunLike.coe_sum,
    Finset.sum_apply, map_smul, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft ⟨M, hM⟩) _ _ fun N ↦ ?_
  rfl

/-- Right composition with any $M \in T$ fixes `groupAvgProj T`. -/
private theorem groupAvgProj_apply_mem {G : Type*} [Fintype G]
    (T : Subgroup (UnitaryOp G)) [Fintype T] {M : UnitaryOp G} (hM : M ∈ T)
    (ψ : EuclideanSpace ℂ G) :
    groupAvgProj T ((M : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ) =
      groupAvgProj T ψ := by
  simp only [groupAvgProj, smul_apply, FunLike.coe_sum,
    Finset.sum_apply]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight ⟨M, hM⟩) _ _ fun N ↦ ?_
  rfl

/-- `groupAvgProj T` is idempotent. -/
private theorem groupAvgProj_idem {G : Type*} [Fintype G]
    (T : Subgroup (UnitaryOp G)) [Fintype T] (ψ : EuclideanSpace ℂ G) :
    groupAvgProj T (groupAvgProj T ψ) = groupAvgProj T ψ := by
  have hne : (Fintype.card T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change ((Fintype.card T : ℂ)⁻¹) •
      (∑ M : T, (M.1 : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)) (groupAvgProj T ψ) =
      groupAvgProj T ψ
  rw [FunLike.coe_sum, Finset.sum_apply]
  have hterm : ∀ M : T,
      (M.1 : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (groupAvgProj T ψ) =
        groupAvgProj T ψ := fun M ↦ mul_groupAvgProj_of_mem T M.2 ψ
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ hne, one_smul]

/-- `groupAvgProj T` is self-adjoint. -/
private theorem groupAvgProj_adjoint {G : Type*} [Fintype G]
    (T : Subgroup (UnitaryOp G)) [Fintype T] :
    ContinuousLinearMap.adjoint (groupAvgProj T) = groupAvgProj T := by
  simp only [groupAvgProj, map_smulₛₗ, map_sum]
  have hstar : starRingEnd ℂ ((Fintype.card T : ℂ)⁻¹) = (Fintype.card T : ℂ)⁻¹ := by simp
  rw [hstar]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv T) _ _ fun M ↦ ?_
  change ContinuousLinearMap.adjoint (M.1 : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) =
    ((M.1⁻¹ : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
  exact (unitaryOp_inv_coe M.1).symm

/-- Trace of `groupAvgProj T` for any phase-free Pauli subgroup $T \le \mathrm{Pauli}(G)$ equals
$|G| / |T|$. -/
private theorem groupAvgProj_trace {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (T : Subgroup (UnitaryOp G)) [Fintype T]
    (hle : T ≤ pauliGroup G) (hph : ∀ ω : Circle, phaseOp ω ∈ T → ω = 1) :
    ∑ g : G, ‖groupAvgProj T (ket g)‖ ^ 2 = (Fintype.card G : ℝ) / (Fintype.card T : ℝ) := by
  classical
  have hinner : ∀ g : G, (‖groupAvgProj T (ket g)‖ ^ 2 : ℂ) =
      ⟪ket g, groupAvgProj T (ket g)⟫_ℂ := by
    intro g
    have h1 : ⟪groupAvgProj T (ket g), groupAvgProj T (ket g)⟫_ℂ =
        ⟪ket g, groupAvgProj T (ket g)⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, groupAvgProj_adjoint, groupAvgProj_idem]
    rw [← h1, inner_self_eq_norm_sq_to_K]
    rfl
  have hsumC : ∑ g : G, (‖groupAvgProj T (ket g)‖ ^ 2 : ℂ) =
      (Fintype.card G : ℂ) / (Fintype.card T : ℂ) := by
    simp_rw [hinner]
    simp only [groupAvgProj, smul_apply, FunLike.coe_sum,
      Finset.sum_apply, inner_smul_right, inner_sum, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hM : ∀ M : T, ∑ g : G, ⟪ket g, (M.1 : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
        (ket g)⟫_ℂ = if M = 1 then (Fintype.card G : ℂ) else 0 := by
      intro M
      let Mp : pauliGroup G := ⟨M.1, hle M.2⟩
      have hdecomp : M.1 = phaseOp (pauliPhase Mp) * pauliX (pauliXPart Mp) *
          pauliZ (pauliZPart Mp) := pauli_decomp Mp
      simp_rw [hdecomp, inner_ket_pauli_ket]
      by_cases hx : pauliXPart Mp = 1
      · simp only [hx, ↓reduceIte, ← Finset.mul_sum]
        rw [sum_char_apply_eq_ite]
        by_cases hχ : pauliZPart Mp = 1
        · simp only [hχ, ↓reduceIte]
          have hM_ph : M.1 = phaseOp (pauliPhase Mp) := by simp [hdecomp, hx, hχ]
          have hω : pauliPhase Mp = 1 := hph _ (hM_ph ▸ M.2)
          have hM1 : M = 1 := Subtype.ext (by change M.1 = 1; rw [hM_ph, hω, phaseOp_one])
          simp [hM1, hω]
        · have hMne : M ≠ 1 := by
            intro h1
            have := (pauli_parts_eq (M := Mp) (ω := 1) (g := 1) (χ := 1)
              (by change M.1 = _; rw [h1]; simp)).2.2
            exact hχ this
          simp [hχ, hMne]
      · have hMne : M ≠ 1 := by
          intro h1
          have := (pauli_parts_eq (M := Mp) (ω := 1) (g := 1) (χ := 1)
            (by change M.1 = _; rw [h1]; simp)).2.1
          exact hx this
        simp [hx, hMne]
    simp_rw [hM]
    rw [Finset.sum_ite_eq' Finset.univ (1 : T)]
    simp [div_eq_inv_mul]
  have hre := congrArg Complex.re hsumC
  rw [Complex.re_sum] at hre
  simp only [← Complex.ofReal_pow, Complex.ofReal_re, ← Complex.ofReal_natCast,
    ← Complex.ofReal_div] at hre
  exact hre

/-- Any phase-free Pauli subgroup $T \le \mathrm{Pauli}(G)$ that fixes a unit vector $\psi$ has
order at most $|G|$. -/
private theorem card_le_of_fixes_unit_vector {G : Type*} [CommGroup G] [Fintype G]
    {T : Subgroup (UnitaryOp G)} (hle : T ≤ pauliGroup G)
    {ψ : EuclideanSpace ℂ G} (hψ : ‖ψ‖ = 1)
    (hfix : ∀ M ∈ T, (M : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ = ψ) :
    Nat.card T ≤ Fintype.card G := by
  classical
  have hph : ∀ ω : Circle, phaseOp ω ∈ T → ω = 1 := by
    intro ω hω
    have h1 := hfix (phaseOp ω) hω
    rw [phaseOp_apply] at h1
    have hne : ψ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hψ; norm_num at hψ
    have h2 : ((ω : ℂ) - 1) • ψ = 0 := by rw [sub_smul, one_smul, h1, sub_self]
    have h3 : (ω : ℂ) - 1 = 0 := (smul_eq_zero.mp h2).resolve_right hne
    exact Subtype.ext (sub_eq_zero.mp h3)
  have : Finite T := finite_of_le_pauli_phase_eq_one hle hph
  let : Fintype T := Fintype.ofFinite T
  have hPψ : groupAvgProj T ψ = ψ := by
    have hne : (Fintype.card T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [groupAvgProj, smul_apply, FunLike.coe_sum,
      Finset.sum_apply]
    have hterm : ∀ M : T, (M.1 : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ = ψ :=
      fun M ↦ hfix M.1 M.2
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hne, one_smul]
  have hcs : ∀ g : G, ‖ψ.ofLp g‖ ^ 2 ≤ ‖groupAvgProj T (ket g)‖ ^ 2 := by
    intro g
    have h1 : ‖⟪ψ, groupAvgProj T (ket g)⟫_ℂ‖ ≤ ‖ψ‖ * ‖groupAvgProj T (ket g)‖ :=
      norm_inner_le_norm _ _
    rw [hψ, one_mul, ← ContinuousLinearMap.adjoint_inner_left, groupAvgProj_adjoint, hPψ,
      ← inner_conj_symm, inner_ket_left] at h1
    rw [Complex.norm_conj] at h1
    nlinarith [norm_nonneg (ψ.ofLp g), norm_nonneg (groupAvgProj T (ket g))]
  have h1 : (1 : ℝ) ≤ (Fintype.card G : ℝ) / (Fintype.card T : ℝ) := by
    calc (1 : ℝ) = ‖ψ‖ ^ 2 := by rw [hψ, one_pow]
      _ = ∑ g : G, ‖ψ.ofLp g‖ ^ 2 := EuclideanSpace.norm_sq_eq ψ
      _ ≤ ∑ g : G, ‖groupAvgProj T (ket g)‖ ^ 2 := Finset.sum_le_sum fun g _ ↦ hcs g
      _ = (Fintype.card G : ℝ) / (Fintype.card T : ℝ) := groupAvgProj_trace T hle hph
  have hTpos : (0 : ℝ) < (Fintype.card T : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hleR : (Fintype.card T : ℝ) ≤ (Fintype.card G : ℝ) := by
    rwa [one_le_div hTpos] at h1
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast hleR

/-- Rank-1 formula for `stabilizerProj S`: if $\psi$ is any unit vector fixed by $S$, then
`stabilizerProj S φ = ⟪ψ, φ⟫_ℂ • ψ` for every $\varphi \in \mathbb{C}[G]$. -/
public theorem stabilizerProj_eq_rankOne {G : Type*} [CommGroup G] [Fintype G]
    {S : Subgroup (UnitaryOp G)} (hS : IsStabilizerSubgroup S) [Fintype S]
    {ψ : EuclideanSpace ℂ G} (hψ : ‖ψ‖ = 1)
    (hfix : ∀ M ∈ S, (M : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ = ψ)
    (φ : EuclideanSpace ℂ G) :
    stabilizerProj S φ = ⟪ψ, φ⟫_ℂ • ψ := by
  classical
  have hPψ : stabilizerProj S ψ = ψ := by
    have hne : (Fintype.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [stabilizerProj, groupAvgProj, smul_apply,
      FunLike.coe_sum, Finset.sum_apply]
    have hterm : ∀ M : S, (M.1 : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ = ψ :=
      fun M ↦ hfix M.1 M.2
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hne, one_smul]
  have hcardS : Fintype.card S = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card, hS.card_eq]
  have htrace : ∑ g : G, ‖stabilizerProj S (ket g)‖ ^ 2 = 1 := by
    rw [stabilizerProj, groupAvgProj_trace S hS.le_pauli hS.phase_eq_one, hcardS,
      div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  have hpyth : ∀ g : G, ‖stabilizerProj S (ket g)‖ ^ 2 =
      ‖ψ.ofLp g‖ ^ 2 + ‖stabilizerProj S (ket g) - ⟪ψ, ket g⟫_ℂ • ψ‖ ^ 2 := by
    intro g
    let r : EuclideanSpace ℂ G := stabilizerProj S (ket g) - ⟪ψ, ket g⟫_ℂ • ψ
    have horth : ⟪⟪ψ, ket g⟫_ℂ • ψ, r⟫_ℂ = 0 := by
      have h1 : ⟪ψ, stabilizerProj S (ket g)⟫_ℂ = ⟪ψ, ket g⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, stabilizerProj, groupAvgProj_adjoint]
        exact congrArg (fun v ↦ ⟪v, ket g⟫_ℂ) hPψ
      rw [inner_smul_left, inner_sub_right, inner_smul_right, h1, inner_self_eq_norm_sq_to_K, hψ]
      simp
    have hadd : stabilizerProj S (ket g) = ⟪ψ, ket g⟫_ℂ • ψ + r := by simp [r]
    have hnorm := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [← hadd] at hnorm
    have hcoeff : ‖⟪ψ, ket g⟫_ℂ • ψ‖ ^ 2 = ‖ψ.ofLp g‖ ^ 2 := by
      rw [norm_smul, hψ, mul_one, ← inner_conj_symm, inner_ket_left, Complex.norm_conj]
    linarith
  have hsum_rem : ∑ g : G, ‖stabilizerProj S (ket g) - ⟪ψ, ket g⟫_ℂ • ψ‖ ^ 2 = 0 := by
    have hsum := Finset.sum_congr rfl (fun g (_ : g ∈ Finset.univ) ↦ hpyth g)
    rw [htrace, Finset.sum_add_distrib, ← EuclideanSpace.norm_sq_eq ψ, hψ, one_pow] at hsum
    linarith
  have hket : ∀ g : G, stabilizerProj S (ket g) = ⟪ψ, ket g⟫_ℂ • ψ := by
    intro g
    have h0 : ‖stabilizerProj S (ket g) - ⟪ψ, ket g⟫_ℂ • ψ‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum_rem g (Finset.mem_univ g)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  rw [← sum_smul_ket φ, map_sum, inner_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [map_smul, inner_smul_right, hket g, smul_smul]

/-- Existence and uniqueness (up to global phase) of the stabilizer state associated with any
stabilizer subgroup $S \le \mathrm{Pauli}(G)$. -/
public theorem exists_unique_stabilizer_state {G : Type*} [CommGroup G] [Fintype G]
    {S : Subgroup (UnitaryOp G)} (hS : IsStabilizerSubgroup S) :
    ∃ ψ : EuclideanSpace ℂ G,
      ‖ψ‖ = 1 ∧
      (∀ M ∈ S, (M : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ = ψ) ∧
      (∀ φ : EuclideanSpace ℂ G, ‖φ‖ = 1 →
        (∀ M ∈ S, (M : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) φ = φ) →
        ∃ ω : Circle, φ = (ω : ℂ) • ψ) := by
  classical
  have : Finite S := hS.finite
  let : Fintype S := Fintype.ofFinite S
  have hcardS : Fintype.card S = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card, hS.card_eq]
  have htrace : ∑ g : G, ‖stabilizerProj S (ket g)‖ ^ 2 = 1 := by
    rw [stabilizerProj, groupAvgProj_trace S hS.le_pauli hS.phase_eq_one, hcardS,
      div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  have hex : ∃ g : G, stabilizerProj S (ket g) ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ g : G, ‖stabilizerProj S (ket g)‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun g _ ↦ by rw [hall g, norm_zero, zero_pow two_ne_zero]
    linarith
  obtain ⟨g₀, hg₀⟩ := hex
  let v := stabilizerProj S (ket g₀)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hg₀
  let ψ : EuclideanSpace ℂ G := ((‖v‖ : ℂ)⁻¹) • v
  have hψ_norm : ‖ψ‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v),
      inv_mul_cancel₀ hv_pos.ne']
  have hψ_fix : ∀ M ∈ S, (M : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ = ψ := by
    intro M hM
    rw [map_smul]
    congr 1
    exact mul_groupAvgProj_of_mem S hM (ket g₀)
  refine ⟨ψ, hψ_norm, hψ_fix, ?_⟩
  intro φ hφ_norm hφ_fix
  have hPφ : stabilizerProj S φ = φ := by
    have hne : (Fintype.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [stabilizerProj, groupAvgProj, smul_apply,
      FunLike.coe_sum, Finset.sum_apply]
    have hterm : ∀ M : S, (M.1 : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) φ = φ :=
      fun M ↦ hφ_fix M.1 M.2
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hne, one_smul]
  have hrank := stabilizerProj_eq_rankOne hS hψ_norm hψ_fix φ
  rw [hPφ] at hrank
  have hnorm_c : ‖⟪ψ, φ⟫_ℂ‖ = 1 := by
    have h := congrArg norm hrank
    rw [hφ_norm, norm_smul, hψ_norm, mul_one] at h
    exact h.symm
  refine ⟨⟨⟪ψ, φ⟫_ℂ, by
    change ⟪ψ, φ⟫_ℂ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm]
    exact hnorm_c⟩, hrank⟩

/-! ### Exact Born-rule measurement distribution for stabilizer states -/

/-- Restriction of the shift projection $\pi_X : \mathrm{Pauli}(G) \to G$ to a stabilizer
subgroup $S$. -/
public noncomputable def stabilizerXHom {G : Type*} [CommGroup G] [Fintype G]
    {S : Subgroup (UnitaryOp G)} (hS : IsStabilizerSubgroup S) : S →* G :=
  (pauliXProj G).comp (Subgroup.inclusion hS.le_pauli)

/-- Action of `stabilizerXHom` on an element `M : S`. -/
public theorem stabilizerXHom_apply {G : Type*} [CommGroup G] [Fintype G]
    {S : Subgroup (UnitaryOp G)} (hS : IsStabilizerSubgroup S) (M : S) :
    stabilizerXHom hS M = pauliXProj G ⟨M.1, hS.le_pauli M.2⟩ := by rfl

/-- Exact Born-rule computational-basis probability distribution of any stabilizer state $\psi$
stabilized by $S$: letting $K = \ker(\pi_X|_S)$ be the diagonal subgroup and
$H = \mathrm{im}(\pi_X|_S) \le G$ be the shift subgroup,
`Cslib.Quantum.measureProb ψ {g}` equals $|H|^{-1}$ if every $M \in K$ fixes $\ket{g}$, and $0$
otherwise. -/
public theorem stabilizer_measureProb_eq {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {S : Subgroup (UnitaryOp G)} (hS : IsStabilizerSubgroup S)
    {ψ : EuclideanSpace ℂ G} (hψ : ‖ψ‖ = 1)
    (hfix : ∀ M ∈ S, (M : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ = ψ)
    (g : G) [Decidable (∀ M ∈ (stabilizerXHom hS).ker,
      (M.1 : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket g) = ket g)] :
    measureProb ψ {g} =
      if (∀ M ∈ (stabilizerXHom hS).ker,
          (M.1 : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket g) = ket g)
      then (Nat.card (stabilizerXHom hS).range : ℝ)⁻¹
      else 0 := by
  classical
  have : Finite S := hS.finite
  let : Fintype S := Fintype.ofFinite S
  let K := (stabilizerXHom hS).ker
  let H := (stabilizerXHom hS).range
  let : Fintype K := Fintype.ofFinite K
  let : Fintype H := Fintype.ofFinite H
  -- Step 1: `measureProb ψ {g} = (⟪ket g, stabilizerProj S (ket g)⟫_ℂ).re`
  have hprob_eq : (measureProb ψ {g} : ℂ) = ⟪ket g, stabilizerProj S (ket g)⟫_ℂ := by
    rw [measureProb, Finset.sum_singleton]
    rw [stabilizerProj_eq_rankOne hS hψ hfix (ket g), inner_smul_right, inner_ket_left]
    have hconj : ⟪ψ, ket g⟫_ℂ = starRingEnd ℂ (ψ.ofLp g) := by
      rw [← inner_conj_symm, inner_ket_left]
    rw [hconj, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  -- Step 2: Diagonal elements in `K` act on `ket g` by a multiplicative character `eig : K →* ℂˣ`
  have hK_act : ∀ M : K,
      ((M.1.1 : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket g) =
        ((pauliPhase ⟨M.1.1, hS.le_pauli M.1.2⟩ : ℂ) *
          (pauliZPart ⟨M.1.1, hS.le_pauli M.1.2⟩ g : ℂ)) • ket g := by
    intro M
    let Mp : pauliGroup G := ⟨M.1.1, hS.le_pauli M.1.2⟩
    have hx1 : pauliXPart Mp = 1 := MonoidHom.mem_ker.mp M.2
    have hdec : M.1.1 = phaseOp (pauliPhase Mp) * pauliX (pauliXPart Mp) *
        pauliZ (pauliZPart Mp) := pauli_decomp Mp
    change (M.1.1 : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket g) =
      ((pauliPhase Mp : ℂ) * (pauliZPart Mp g : ℂ)) • ket g
    rw [hdec, hx1, pauliX_one, mul_one, unitaryOp_mul_apply, pauliZ_ket, map_smul, phaseOp_apply,
      smul_smul, mul_comm]
  let eig : K →* ℂˣ :=
    { toFun := fun M ↦ Units.mk0 ((pauliPhase ⟨M.1.1, hS.le_pauli M.1.2⟩ : ℂ) *
          (pauliZPart ⟨M.1.1, hS.le_pauli M.1.2⟩ g : ℂ))
        (mul_ne_zero (Circle.coe_ne_zero _) (Units.ne_zero _))
      map_one' := by
        apply Units.ext
        have h1 := hK_act 1
        have h2 := congrArg (fun v : EuclideanSpace ℂ G ↦ v.ofLp g) h1
        simpa [ket_apply] using h2.symm
      map_mul' := fun A B ↦ by
        apply Units.ext
        have hAB := hK_act (A * B)
        have hA := hK_act A
        have hB := hK_act B
        have hmul : (((A * B).1.1 : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
            (ket g) =
            ((pauliPhase ⟨A.1.1, hS.le_pauli A.1.2⟩ : ℂ) *
              (pauliZPart ⟨A.1.1, hS.le_pauli A.1.2⟩ g : ℂ) *
              ((pauliPhase ⟨B.1.1, hS.le_pauli B.1.2⟩ : ℂ) *
                (pauliZPart ⟨B.1.1, hS.le_pauli B.1.2⟩ g : ℂ))) • ket g := by
          change ((A.1.1 * B.1.1 : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
            (ket g) = _
          rw [unitaryOp_mul_apply, hB, map_smul, hA, smul_smul, mul_comm]
        have h2 := congrArg (fun v : EuclideanSpace ℂ G ↦ v.ofLp g) (hAB.symm.trans hmul)
        simpa [ket_apply] using h2 }
  -- Step 3: Evaluate `⟪ket g, stabilizerProj S (ket g)⟫_ℂ` by restricting the sum to `K`
  have hsum_S : ∑ M : S, ⟪ket g, (M.1 : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket g)⟫_ℂ =
      ∑ M : K, (eig M : ℂ) := by
    have hzero : ∀ M : S, M ∉ K →
        ⟪ket g, (M.1 : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket g)⟫_ℂ = 0 := by
      intro M hM
      have hne : pauliXPart ⟨M.1, hS.le_pauli M.2⟩ ≠ 1 := hM
      rw [pauli_decomp ⟨M.1, hS.le_pauli M.2⟩, inner_ket_pauli_ket]
      simp [hne]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∈ K)))]
    · refine Finset.sum_bij (fun M _ ↦ M.1) (fun M _ ↦ by simp [M.2])
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun M hM ↦ ⟨⟨M, (Finset.mem_filter.mp hM).2⟩,
          Finset.mem_univ _, rfl⟩) ?_ |>.symm
      intro M _
      rw [hK_act M, inner_smul_right, inner_ket_left, ket_apply]
      simp [eig]
    · intro M _ hM
      exact hzero M (by simpa using hM)
  -- Step 4: Equate the fixing predicate with `∀ M : K, eig M = 1`
  have hiff : (∀ M ∈ K, (M.1 : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket g) = ket g) ↔
      (∀ M : K, eig M = 1) := by
    constructor
    · intro h M
      apply Units.ext
      have h1 := (hK_act M).symm.trans (h M.1 M.2)
      have h2 := congrArg (fun v : EuclideanSpace ℂ G ↦ v.ofLp g) h1
      simpa [eig, ket_apply] using h2
    · intro h M hM
      have h1 := congrArg Units.val (h ⟨M, hM⟩)
      change (pauliPhase ⟨M.1, hS.le_pauli M.2⟩ : ℂ) *
        (pauliZPart ⟨M.1, hS.le_pauli M.2⟩ g : ℂ) = 1 at h1
      rw [hK_act ⟨M, hM⟩, h1, one_smul]
  -- Step 5: First isomorphism theorem `|G| = |S| = |K| * |H|`
  have hcard_mul : Fintype.card G = Fintype.card K * Fintype.card H := by
    have hquot : Nat.card (S ⧸ K) = Nat.card H :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange (stabilizerXHom hS)).toEquiv
    have hlag : Nat.card S = Nat.card (S ⧸ K) * Nat.card K :=
      Subgroup.card_eq_card_quotient_mul_card_subgroup K
    rw [hS.card_eq, hquot, mul_comm, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hlag
    exact hlag
  have hvalC : ⟪ket g, stabilizerProj S (ket g)⟫_ℂ =
      if (∀ M ∈ K, (M.1 : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket g) = ket g)
      then (Fintype.card H : ℂ)⁻¹
      else 0 := by
    simp only [stabilizerProj, groupAvgProj, smul_apply,
      FunLike.coe_sum, Finset.sum_apply, inner_smul_right, inner_sum]
    rw [hsum_S, sum_hom_units_eq_ite]
    have hcardS : (Fintype.card S : ℂ) = (Fintype.card K : ℂ) * (Fintype.card H : ℂ) := by
      have : Fintype.card S = Fintype.card G := by rw [← Nat.card_eq_fintype_card, hS.card_eq]
      rw [this, hcard_mul, Nat.cast_mul]
    by_cases hcond : ∀ M ∈ K, (M.1 : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket g) = ket g
    · have hcond' : ∀ M : K, eig M = 1 := hiff.mp hcond
      simp only [iff_true_intro hcond, iff_true_intro hcond', ↓reduceIte, hcardS, mul_inv_rev]
      have hK_ne : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp [hK_ne]
    · have hcond' : ¬ ∀ M : K, eig M = 1 := fun h ↦ hcond (hiff.mpr h)
      simp only [iff_false_intro hcond, iff_false_intro hcond', ↓reduceIte, mul_zero]
  rw [hvalC] at hprob_eq
  have hre := congrArg Complex.re hprob_eq
  rw [Complex.ofReal_re] at hre
  rw [hre, Nat.card_eq_fintype_card]
  change (if (∀ M ∈ K, (M.1 : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket g) = ket g)
      then (Fintype.card H : ℂ)⁻¹ else 0).re =
    if (∀ M ∈ K, (M.1 : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket g) = ket g)
      then (Fintype.card H : ℝ)⁻¹ else 0
  by_cases hcond : ∀ M ∈ K, (M.1 : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket g) = ket g
  · simp only [iff_true_intro hcond, ↓reduceIte, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      Complex.ofReal_re]
  · simp only [iff_false_intro hcond, ↓reduceIte, Complex.zero_re]

/-! ### Initial state $\ket{1}$ and Clifford conjugation update -/

/-- The stabilizer subgroup $\{ Z_\chi \mid \chi \in \widehat{G} \}$ of the computational basis
state $\ket{1}$. -/
public noncomputable def ketOneStabilizer (G : Type*) [CommGroup G] [Fintype G] :
    Subgroup (UnitaryOp G) where
  carrier := { U | ∃ χ : Char G, U = pauliZ χ }
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by rintro _ _ ⟨χ₁, rfl⟩ ⟨χ₂, rfl⟩; exact ⟨χ₁ * χ₂, pauliZ_mul χ₁ χ₂⟩
  inv_mem' := by rintro _ ⟨χ, rfl⟩; exact ⟨χ⁻¹, pauliZ_inv χ⟩

/-- Membership characterization for `ketOneStabilizer G`. -/
public theorem mem_ketOneStabilizer_iff {G : Type*} [CommGroup G] [Fintype G] {U : UnitaryOp G} :
    U ∈ ketOneStabilizer G ↔ ∃ χ : Char G, U = pauliZ χ := by rfl

/-- `ketOneStabilizer G` is a stabilizer subgroup and stabilizes $\ket{1}$. -/
public theorem stabilizer_ket_one (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] :
    IsStabilizerSubgroup (ketOneStabilizer G) ∧
      ∀ M ∈ ketOneStabilizer G,
        (M : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket (1 : G)) = ket (1 : G) := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rintro _ ⟨χ, rfl⟩; exact pauliZ_mem_pauliGroup χ
    · rintro _ ⟨χ₁, rfl⟩ _ ⟨χ₂, rfl⟩; rw [pauliZ_mul, pauliZ_mul, mul_comm]
    · rintro ω ⟨χ, h⟩
      have h1 : phaseOp ω * pauliX (1 : G) * pauliZ 1 = phaseOp 1 * pauliX (1 : G) * pauliZ χ := by
        simpa using h
      exact (pauli_normal_form_unique h1).1
    · let e : Char G ≃ ketOneStabilizer G :=
        { toFun := fun χ ↦ ⟨pauliZ χ, ⟨χ, rfl⟩⟩
          invFun := fun M ↦ M.2.choose
          left_inv := fun χ ↦ by
            have h := (⟨pauliZ χ, ⟨χ, rfl⟩⟩ : ketOneStabilizer G).2.choose_spec
            have h1 : phaseOp 1 * pauliX (1 : G) * pauliZ χ =
                phaseOp 1 * pauliX (1 : G) * pauliZ
                  (⟨pauliZ χ, ⟨χ, rfl⟩⟩ : ketOneStabilizer G).2.choose := by simpa using h
            exact (pauli_normal_form_unique h1).2.2.symm
          right_inv := fun M ↦ Subtype.ext M.2.choose_spec.symm }
      rw [← Nat.card_congr e, Nat.card_eq_fintype_card, card_char_eq]
  · rintro _ ⟨χ, rfl⟩
    simp [pauliZ_ket]

/-- Conjugate of a subgroup $S \le \mathrm{U}(\mathbb{C}[G])$ by a unitary $U$. -/
public noncomputable def conjSubgroup {G : Type*} [Fintype G] (U : UnitaryOp G)
    (S : Subgroup (UnitaryOp G)) : Subgroup (UnitaryOp G) :=
  S.map (MulAut.conj U).toMonoidHom

/-- `conjSubgroup U S` as a subgroup map under `MulAut.conj U`. -/
public theorem conjSubgroup_eq_map {G : Type*} [Fintype G] (U : UnitaryOp G)
    (S : Subgroup (UnitaryOp G)) :
    conjSubgroup U S = S.map (MulAut.conj U).toMonoidHom := by rfl

/-- Membership in `conjSubgroup U S`. -/
public theorem mem_conjSubgroup_iff {G : Type*} [Fintype G] {U : UnitaryOp G}
    {S : Subgroup (UnitaryOp G)} {N : UnitaryOp G} :
    N ∈ conjSubgroup U S ↔ ∃ M ∈ S, U * M * U⁻¹ = N := by
  simp [conjSubgroup, MulAut.conj_apply]

/-- Conjugation by a Clifford operator $U \in \mathrm{Cliff}(G)$ preserves stabilizer subgroups
and transforms the stabilizer state $\psi \mapsto U\psi$. -/
public theorem stabilizer_clifford_conj {G : Type*} [CommGroup G] [Fintype G]
    {U : UnitaryOp G} (hU : U ∈ cliffordGroup G)
    {S : Subgroup (UnitaryOp G)} (hS : IsStabilizerSubgroup S)
    {ψ : EuclideanSpace ℂ G}
    (hfix : ∀ M ∈ S, (M : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ = ψ) :
    IsStabilizerSubgroup (conjSubgroup U S) ∧
      ∀ N ∈ conjSubgroup U S,
        (N : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
          ((U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ) =
          (U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro N hN
      obtain ⟨M, hM, rfl⟩ := mem_conjSubgroup_iff.mp hN
      exact mem_cliffordGroup_iff.mp hU M (hS.le_pauli hM)
    · intro A hA B hB
      obtain ⟨M₁, hM₁, rfl⟩ := mem_conjSubgroup_iff.mp hA
      obtain ⟨M₂, hM₂, rfl⟩ := mem_conjSubgroup_iff.mp hB
      have h1 : (U * M₁ * U⁻¹) * (U * M₂ * U⁻¹) = U * (M₁ * M₂) * U⁻¹ := by group
      have h2 : (U * M₂ * U⁻¹) * (U * M₁ * U⁻¹) = U * (M₂ * M₁) * U⁻¹ := by group
      rw [h1, h2, hS.comm M₁ hM₁ M₂ hM₂]
    · intro ω hω
      obtain ⟨M, hM, hEq⟩ := mem_conjSubgroup_iff.mp hω
      have hM_eq : M = phaseOp ω := by
        have h1 : U * M * U⁻¹ = U * phaseOp ω * U⁻¹ := by
          rw [hEq, ← phaseOp_comm ω U, mul_assoc, mul_inv_cancel, mul_one]
        exact mul_left_cancel (mul_right_cancel h1)
      exact hS.phase_eq_one ω (hM_eq ▸ hM)
    · let e : S ≃ conjSubgroup U S :=
        { toFun := fun M ↦ ⟨U * M.1 * U⁻¹, mem_conjSubgroup_iff.mpr ⟨M.1, M.2, rfl⟩⟩
          invFun := fun N ↦ ⟨U⁻¹ * N.1 * U, by
            obtain ⟨M, hM, hEq⟩ := mem_conjSubgroup_iff.mp N.2
            have : U⁻¹ * N.1 * U = M := by rw [← hEq]; group
            rwa [this]⟩
          left_inv := fun M ↦ Subtype.ext (by group)
          right_inv := fun N ↦ Subtype.ext (by group) }
      rw [← Nat.card_congr e, hS.card_eq]
  · intro N hN
    obtain ⟨M, hM, rfl⟩ := mem_conjSubgroup_iff.mp hN
    rw [unitaryOp_mul_apply, unitaryOp_mul_apply, ← unitaryOp_mul_apply U⁻¹ U, inv_mul_cancel,
      unitaryOp_one_apply, hfix M hM]

/-! ### Intermediate projective measurements of finite-order Pauli operators -/

/-- Cyclic $+1$ permutation on `Fin r` for $r > 0$. -/
private def finSuccPerm {r : ℕ} (hr : 0 < r) : Equiv.Perm (Fin r) where
  toFun j := if h : j.1 + 1 < r then ⟨j.1 + 1, h⟩ else ⟨0, hr⟩
  invFun j := if h : 0 < j.1 then ⟨j.1 - 1, by omega⟩ else ⟨r - 1, by omega⟩
  left_inv j := by
    have hj := j.2
    dsimp only
    by_cases h : j.1 + 1 < r
    · have hpos : 0 < j.1 + 1 := by omega
      simp only [h, ↓reduceDIte, Fin.val_mk, hpos]
      apply Fin.ext; dsimp only; omega
    · have h0 : ¬ 0 < (0 : ℕ) := by omega
      simp only [h, ↓reduceDIte, Fin.val_mk, h0]
      apply Fin.ext; dsimp only; omega
  right_inv j := by
    have hj := j.2
    dsimp only
    by_cases h : 0 < j.1
    · have hlt : j.1 - 1 + 1 < r := by omega
      simp only [h, ↓reduceDIte, Fin.val_mk, hlt]
      apply Fin.ext; dsimp only; omega
    · have hlt : ¬ (r - 1 + 1 < r) := by omega
      simp only [h, ↓reduceDIte, Fin.val_mk, hlt]
      apply Fin.ext; dsimp only; omega

/-- Negation permutation $j \mapsto (-j) \bmod r$ on `Fin r` for $r > 0$. -/
private def finNegPerm {r : ℕ} (hr : 0 < r) : Equiv.Perm (Fin r) where
  toFun j := if h : j.1 = 0 then ⟨0, hr⟩ else ⟨r - j.1, by have := j.2; omega⟩
  invFun j := if h : j.1 = 0 then ⟨0, hr⟩ else ⟨r - j.1, by have := j.2; omega⟩
  left_inv j := by
    have hj := j.2
    dsimp only
    by_cases h : j.1 = 0
    · simp only [h, ↓reduceDIte, Fin.val_mk]
      apply Fin.ext; dsimp only; omega
    · have hne : ¬ (r - j.1 = 0) := by omega
      simp only [h, ↓reduceDIte, Fin.val_mk, hne]
      apply Fin.ext; dsimp only; omega
  right_inv j := by
    have hj := j.2
    dsimp only
    by_cases h : j.1 = 0
    · simp only [h, ↓reduceDIte, Fin.val_mk]
      apply Fin.ext; dsimp only; omega
    · have hne : ¬ (r - j.1 = 0) := by omega
      simp only [h, ↓reduceDIte, Fin.val_mk, hne]
      apply Fin.ext; dsimp only; omega

/-- Spectral projector $\Pi_\zeta = r^{-1} \sum_{j=0}^{r-1} \zeta^{-j} Q^j$ onto the
$\zeta$-eigenspace of a unitary operator $Q$ satisfying $Q^r = 1$. -/
public noncomputable def pauliSpectralProj {G : Type*} [Fintype G]
    (Q : UnitaryOp G) (r : ℕ) (ζ : Circle) :
    EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G :=
  ((r : ℂ)⁻¹) • ∑ j : Fin r, (((ζ⁻¹ : Circle) : ℂ) ^ j.1) •
    ((Q ^ j.1 : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)

/-- Action of $Q$ on `pauliSpectralProj Q r ζ` multiplies by $\zeta$. -/
private theorem pauliSpectralProj_eigen {G : Type*} [Fintype G]
    {Q : UnitaryOp G} {r : ℕ} (hr : 0 < r) (hQr : Q ^ r = 1)
    {ζ : Circle} (hζr : ζ ^ r = 1) (ψ : EuclideanSpace ℂ G) :
    (Q : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (pauliSpectralProj Q r ζ ψ) =
      (ζ : ℂ) • pauliSpectralProj Q r ζ ψ := by
  simp only [pauliSpectralProj, smul_apply, FunLike.coe_sum,
    Finset.sum_apply, map_smul, map_sum]
  rw [smul_comm]
  congr 1
  rw [Finset.smul_sum]
  have hζ_inv : ((ζ⁻¹ : Circle) : ℂ) ^ r = 1 := by
    rw [← Circle.coe_pow, inv_pow, hζr, inv_one, Circle.coe_one]
  have hζ_mul : (ζ : ℂ) * ((ζ⁻¹ : Circle) : ℂ) = 1 := by
    rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  refine Fintype.sum_equiv (finSuccPerm hr) _ _ fun j ↦ ?_
  rw [← unitaryOp_mul_apply, ← pow_succ', smul_smul]
  by_cases h : j.1 + 1 < r
  · have hstep : (finSuccPerm hr j).1 = j.1 + 1 := by simp [finSuccPerm, h]
    rw [hstep]
    congr 1
    rw [pow_succ', ← mul_assoc, hζ_mul, one_mul]
  · have hj : j.1 + 1 = r := by omega
    have hstep : (finSuccPerm hr j).1 = 0 := by simp [finSuccPerm, h]
    rw [hstep, pow_zero, pow_zero, hj, hQr, mul_one]
    have h1 : (ζ : ℂ) * ((ζ⁻¹ : Circle) : ℂ) ^ (j.1 + 1) = ((ζ⁻¹ : Circle) : ℂ) ^ j.1 := by
      rw [pow_succ', ← mul_assoc, hζ_mul, one_mul]
    rw [hj, hζ_inv, mul_one] at h1
    rw [h1]

/-- `pauliSpectralProj Q r ζ` is self-adjoint when $Q^r = 1$ and $\zeta^r = 1$. -/
private theorem pauliSpectralProj_adjoint {G : Type*} [Fintype G]
    {Q : UnitaryOp G} {r : ℕ} (hr : 0 < r) (hQr : Q ^ r = 1)
    {ζ : Circle} (hζr : ζ ^ r = 1) :
    ContinuousLinearMap.adjoint (pauliSpectralProj Q r ζ) = pauliSpectralProj Q r ζ := by
  simp only [pauliSpectralProj, map_smulₛₗ, map_sum]
  have hrstar : starRingEnd ℂ ((r : ℂ)⁻¹) = (r : ℂ)⁻¹ := by simp
  rw [hrstar]
  congr 1
  refine Fintype.sum_equiv (finNegPerm hr) _ _ fun j ↦ ?_
  have hQinv : (Q ^ j.1)⁻¹ = Q ^ (finNegPerm hr j).1 := by
    by_cases h : j.1 = 0
    · simp [finNegPerm, h]
    · have hstep : (finNegPerm hr j).1 = r - j.1 := by simp [finNegPerm, h]
      rw [hstep]
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_add, show j.1 + (r - j.1) = r by omega, hQr]
  have hZinv : starRingEnd ℂ (((ζ⁻¹ : Circle) : ℂ) ^ j.1) =
      ((ζ⁻¹ : Circle) : ℂ) ^ (finNegPerm hr j).1 := by
    rw [map_pow, ← Circle.coe_inv_eq_conj, inv_inv]
    by_cases h : j.1 = 0
    · simp [finNegPerm, h]
    · have hstep : (finNegPerm hr j).1 = r - j.1 := by simp [finNegPerm, h]
      rw [hstep, ← Circle.coe_pow, ← Circle.coe_pow]
      congr 1
      have h1 : (ζ ^ j.1 : Circle) * (ζ ^ (r - j.1) : Circle) = 1 := by
        rw [← pow_add, show j.1 + (r - j.1) = r by omega, hζr]
      have h2 : (ζ⁻¹ ^ (r - j.1) : Circle) * (ζ ^ (r - j.1) : Circle) = 1 := by
        rw [inv_pow, inv_mul_cancel]
      exact mul_right_cancel (G := Circle) (h1.trans h2.symm)
  change starRingEnd ℂ (((ζ⁻¹ : Circle) : ℂ) ^ j.1) •
      ContinuousLinearMap.adjoint ((Q ^ j.1 : UnitaryOp G) :
        EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) =
    (((ζ⁻¹ : Circle) : ℂ) ^ (finNegPerm hr j).1) •
      ((Q ^ (finNegPerm hr j).1 : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
  rw [hZinv, ← unitaryOp_inv_coe, hQinv]

/-- `pauliSpectralProj Q r ζ` is idempotent when $Q^r = 1$ and $\zeta^r = 1$. -/
private theorem pauliSpectralProj_idem {G : Type*} [Fintype G]
    {Q : UnitaryOp G} {r : ℕ} (hr : 0 < r) (hQr : Q ^ r = 1)
    {ζ : Circle} (hζr : ζ ^ r = 1) (ψ : EuclideanSpace ℂ G) :
    pauliSpectralProj Q r ζ (pauliSpectralProj Q r ζ ψ) = pauliSpectralProj Q r ζ ψ := by
  have hne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hpow_eig : ∀ k : ℕ, ((Q ^ k : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
      (pauliSpectralProj Q r ζ ψ) = ((ζ : ℂ) ^ k) • pauliSpectralProj Q r ζ ψ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', unitaryOp_mul_apply, ih, map_smul, pauliSpectralProj_eigen hr hQr hζr,
        smul_smul, pow_succ', mul_comm]
  change ((r : ℂ)⁻¹) • (∑ j : Fin r, (((ζ⁻¹ : Circle) : ℂ) ^ j.1) •
      ((Q ^ j.1 : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G))
      (pauliSpectralProj Q r ζ ψ) = pauliSpectralProj Q r ζ ψ
  rw [FunLike.coe_sum, Finset.sum_apply]
  have hterm : ∀ j : Fin r,
      ((((ζ⁻¹ : Circle) : ℂ) ^ j.1) •
        ((Q ^ j.1 : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G))
          (pauliSpectralProj Q r ζ ψ) = pauliSpectralProj Q r ζ ψ := fun j ↦ by
    rw [smul_apply, hpow_eig j.1, smul_smul, ← mul_pow, ← Circle.coe_mul, inv_mul_cancel,
      Circle.coe_one, one_pow, one_smul]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- Intermediate projective measurement theorem for stabilizer states over an arbitrary finite
abelian group $G$ (Bermejo-Vega–Van den Nest, cited at `main.tex:395`):
measuring any finite-order Pauli observable $Q \in \mathrm{Pauli}(G)$ ($Q^r = 1$, $r > 0$) on a
stabilizer state $\psi$ stabilized by $S$:
1. Let $c : S \to U(1)$ be the commutation character $c(M) = \eta(Q, M)$, $S_0 = \ker(c)$, and
   $m = |\mathrm{im}(c)|$. Then $m \mid r$ and $Q^m \psi = \beta \psi$ for a unique
   $\beta \in U(1)$.
2. For every $r$-th root of unity $\zeta \in U(1)$:
   - If $\zeta^m = \beta$, outcome $\zeta$ occurs with exact probability
     $\|\Pi_\zeta \psi\|^2 = 1/m$, the updated subgroup
     $S_\zeta = S_0 \vee \langle \zeta^{-1} Q \rangle$ is a stabilizer subgroup, and the
     post-measurement unit state $\sqrt{m}\, \Pi_\zeta \psi$ is stabilized by $S_\zeta$.
   - If $\zeta^m \ne \beta$, $\Pi_\zeta \psi = 0$ (probability $0$). -/
public theorem stabilizer_pauli_measurement_update {G : Type*} [CommGroup G] [Fintype G]
    {S : Subgroup (UnitaryOp G)} (hS : IsStabilizerSubgroup S)
    {ψ : EuclideanSpace ℂ G} (hψ : ‖ψ‖ = 1)
    (hfix : ∀ M ∈ S, (M : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ = ψ)
    {Q : UnitaryOp G} (hQ : Q ∈ pauliGroup G) {r : ℕ} (hr : 0 < r) (hQr : Q ^ r = 1) :
    let c : S →* Circle := (pauliCommHom ⟨Q, hQ⟩).comp (Subgroup.inclusion hS.le_pauli)
    let m : ℕ := Nat.card c.range
    m ∣ r ∧ ∃ β : Circle,
      ((Q ^ m : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ = (β : ℂ) • ψ ∧
      ∀ ζ : Circle, ζ ^ r = 1 →
        (ζ ^ m = β →
          ‖pauliSpectralProj Q r ζ ψ‖ ^ 2 = (m : ℝ)⁻¹ ∧
          let Sζ : Subgroup (UnitaryOp G) :=
            c.ker.map S.subtype ⊔ Subgroup.zpowers (phaseOp ζ⁻¹ * Q)
          IsStabilizerSubgroup Sζ ∧
          ‖((Real.sqrt m : ℝ) : ℂ) • pauliSpectralProj Q r ζ ψ‖ = 1 ∧
          ∀ N ∈ Sζ, (N : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
            (((Real.sqrt m : ℝ) : ℂ) • pauliSpectralProj Q r ζ ψ) =
            ((Real.sqrt m : ℝ) : ℂ) • pauliSpectralProj Q r ζ ψ) ∧
        (ζ ^ m ≠ β → pauliSpectralProj Q r ζ ψ = 0) := by
  classical
  have : Finite S := hS.finite
  let : Fintype S := Fintype.ofFinite S
  let c : S →* Circle := (pauliCommHom ⟨Q, hQ⟩).comp (Subgroup.inclusion hS.le_pauli)
  let : Fintype c.range := Fintype.ofFinite c.range
  let : Fintype c.ker := Fintype.ofFinite c.ker
  let m : ℕ := Nat.card c.range
  have hm_eq : m = Fintype.card c.range := Nat.card_eq_fintype_card
  have hm_pos : 0 < m := by rw [hm_eq]; exact Fintype.card_pos
  -- Step 1: Commutation phase of `Q ^ k` with `M : S` is `(c M) ^ k`
  have hQpow_comm : ∀ (k : ℕ) (M : S),
      Q ^ k * M.1 = phaseOp ((c M) ^ k) * (M.1 * Q ^ k) := by
    intro k M
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : Q * M.1 = phaseOp (c M) * (M.1 * Q) :=
        pauli_mul_comm_phase ⟨Q, hQ⟩ ⟨M.1, hS.le_pauli M.2⟩
      calc Q ^ (k + 1) * M.1 = Q ^ k * (Q * M.1) := by rw [pow_succ, mul_assoc]
        _ = Q ^ k * (phaseOp (c M) * (M.1 * Q)) := by rw [h1]
        _ = phaseOp (c M) * ((Q ^ k * M.1) * Q) := by
            rw [← mul_assoc, ← phaseOp_comm (c M) (Q ^ k)]; simp only [mul_assoc]
        _ = phaseOp (c M) * ((phaseOp ((c M) ^ k) * (M.1 * Q ^ k)) * Q) := by rw [ih]
        _ = phaseOp ((c M) ^ (k + 1)) * (M.1 * Q ^ (k + 1)) := by
            rw [pow_succ', ← mul_assoc, ← mul_assoc, phaseOp_mul]
            simp only [mul_assoc, pow_succ]
  -- Step 2: `m ∣ r` via `card_dvd_of_pow_eq_one_circle`
  have hc_pow_r : ∀ x ∈ c.range, x ^ r = 1 := by
    rintro x ⟨M, rfl⟩
    have h1 := hQpow_comm r M
    rw [hQr, one_mul, mul_one] at h1
    have h2 : phaseOp ((c M) ^ r) * M.1 = phaseOp 1 * M.1 := by simpa using h1.symm
    have h3 : phaseOp ((c M) ^ r) = (phaseOp 1 : UnitaryOp G) := mul_right_cancel h2
    have h4 := congrArg (fun U : UnitaryOp G ↦
      ((U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket (1 : G))).ofLp 1) h3
    simp only [phaseOp_apply_ofLp, ket_apply, ↓reduceIte, mul_one, Circle.coe_one] at h4
    exact Subtype.ext h4
  have hm_dvd_r : m ∣ r := by
    rw [hm_eq]
    exact card_dvd_of_pow_eq_one_circle c.range hc_pow_r
  -- Step 3: `Q ^ m` commutes with all of `S`, hence fixes `ψ` up to a unique phase `β : Circle`
  have hQm_comm : ∀ M : S, Q ^ m * M.1 = M.1 * Q ^ m := by
    intro M
    have hcm : (c M) ^ m = 1 := by
      have h1 : (⟨c M, ⟨M, rfl⟩⟩ : c.range) ^ Fintype.card c.range = 1 :=
        pow_card_eq_one (x := (⟨c M, ⟨M, rfl⟩⟩ : c.range))
      rw [hm_eq]
      exact congrArg Subtype.val h1
    rw [hQpow_comm m M, hcm, phaseOp_one, one_mul]
  have hQm_fix : ∀ M ∈ S, (M : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
      (((Q ^ m : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ) =
      ((Q ^ m : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ := by
    intro M hM
    rw [← unitaryOp_mul_apply, ← hQm_comm ⟨M, hM⟩, unitaryOp_mul_apply, hfix M hM]
  have hQm_norm :
      ‖((Q ^ m : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ‖ = 1 := by
    rw [Unitary.norm_map, hψ]
  obtain ⟨ψ₀, hψ₀_norm, hψ₀_fix, hψ₀_uniq⟩ := exists_unique_stabilizer_state hS
  obtain ⟨ω₁, hω₁⟩ := hψ₀_uniq ψ hψ hfix
  obtain ⟨ω₂, hω₂⟩ := hψ₀_uniq _ hQm_norm hQm_fix
  let β : Circle := ω₂ * ω₁⁻¹
  have hQm_eig : ((Q ^ m : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ =
      (β : ℂ) • ψ := by
    rw [hω₂, hω₁, smul_smul, ← Circle.coe_mul]
    congr 1
    simp [β]
  -- Step 4: For `m ∤ k`, `⟪ψ, Q ^ k ψ⟫_ℂ = 0`; for `k = m * t`, `⟪ψ, Q ^ k ψ⟫_ℂ = β ^ t`
  have hinner_zero : ∀ k : ℕ, ¬ (m ∣ k) →
      ⟪ψ, ((Q ^ k : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ⟫_ℂ = 0 := by
    intro k hndvd
    have hrem_pos : 0 < k % m := Nat.pos_of_ne_zero (fun h ↦ hndvd (Nat.dvd_of_mod_eq_zero h))
    have hrem_lt : k % m < m := Nat.mod_lt k hm_pos
    have hex : ∃ M : S, (c M) ^ k ≠ 1 := by
      by_contra hall
      push Not at hall
      have hpow_rem : ∀ x ∈ c.range, x ^ (k % m) = 1 := by
        rintro x ⟨M, rfl⟩
        have hxm : (c M) ^ m = 1 := by
          have h1 : (⟨c M, ⟨M, rfl⟩⟩ : c.range) ^ Fintype.card c.range = 1 :=
            pow_card_eq_one (x := (⟨c M, ⟨M, rfl⟩⟩ : c.range))
          rw [hm_eq]; exact congrArg Subtype.val h1
        have hdiv : k = m * (k / m) + k % m := (Nat.div_add_mod k m).symm
        have hxk := hall M
        rw [hdiv, pow_add, pow_mul, hxm, one_pow, one_mul] at hxk
        exact hxk
      have hle := card_le_of_pow_eq_one_circle c.range hrem_pos hpow_rem
      omega
    obtain ⟨M, hM⟩ := hex
    have hne : (((c M) ^ k : Circle) : ℂ) ≠ 1 := fun h ↦ hM (Subtype.ext h)
    have hshift : ⟪ψ, ((Q ^ k : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ⟫_ℂ =
        (((c M) ^ k : Circle) : ℂ) *
          ⟪ψ, ((Q ^ k : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ⟫_ℂ := by
      calc ⟪ψ, ((Q ^ k : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ⟫_ℂ
          = ⟪ψ, ((Q ^ k * M.1 : UnitaryOp G) :
              EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ⟫_ℂ := by
              rw [unitaryOp_mul_apply, hfix M.1 M.2]
        _ = ⟪ψ, ((phaseOp ((c M) ^ k) * (M.1 * Q ^ k) : UnitaryOp G) :
              EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ⟫_ℂ := by rw [hQpow_comm k M]
        _ = (((c M) ^ k : Circle) : ℂ) *
              ⟪ψ, ((M.1 : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
                (((Q ^ k : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ)⟫_ℂ := by
              rw [unitaryOp_mul_apply, phaseOp_apply, inner_smul_right, unitaryOp_mul_apply]
        _ = (((c M) ^ k : Circle) : ℂ) *
              ⟪ψ, ((Q ^ k : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ⟫_ℂ := by
              congr 1
              rw [← ContinuousLinearMap.adjoint_inner_left, ← unitaryOp_inv_coe,
                hfix M.1⁻¹ (S.inv_mem M.2)]
    have hsub : ((((c M) ^ k : Circle) : ℂ) - 1) *
        ⟪ψ, ((Q ^ k : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ⟫_ℂ = 0 := by
      linear_combination -hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
  have hQmt : ∀ t : ℕ,
      ((Q ^ (m * t) : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ =
        ((β ^ t : Circle) : ℂ) • ψ := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [mul_add, mul_one, pow_add, unitaryOp_mul_apply, hQm_eig, map_smul, ih, smul_smul,
        pow_succ', ← Circle.coe_mul, mul_comm]
  -- Step 5: Compute `‖pauliSpectralProj Q r ζ ψ‖^2` for any `r`-th root of unity `ζ`
  have ⟨q, hqr⟩ := hm_dvd_r
  have hq_pos : 0 < q := by
    by_contra hq0
    have : q = 0 := by omega
    rw [this, mul_zero] at hqr
    omega
  have hnorm_sq : ∀ ζ : Circle, ζ ^ r = 1 →
      ‖pauliSpectralProj Q r ζ ψ‖ ^ 2 = if ζ ^ m = β then (m : ℝ)⁻¹ else 0 := by
    intro ζ hζr
    have hinner : (‖pauliSpectralProj Q r ζ ψ‖ ^ 2 : ℂ) = ⟪ψ, pauliSpectralProj Q r ζ ψ⟫_ℂ := by
      have h1 : ⟪pauliSpectralProj Q r ζ ψ, pauliSpectralProj Q r ζ ψ⟫_ℂ =
          ⟪ψ, pauliSpectralProj Q r ζ ψ⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, pauliSpectralProj_adjoint hr hQr hζr,
          pauliSpectralProj_idem hr hQr hζr]
      rw [← h1, inner_self_eq_norm_sq_to_K]; rfl
    have hsumC : ⟪ψ, pauliSpectralProj Q r ζ ψ⟫_ℂ =
        ((r : ℂ)⁻¹) * ∑ t : Fin q, (((ζ⁻¹ ^ m * β) ^ t.1 : Circle) : ℂ) := by
      simp only [pauliSpectralProj, smul_apply, FunLike.coe_sum,
        Finset.sum_apply, inner_smul_right, inner_sum]
      congr 1
      have hfilt : ∑ j : Fin r, (((ζ⁻¹ : Circle) : ℂ) ^ j.1) *
            ⟪ψ, ((Q ^ j.1 : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ⟫_ℂ =
          ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ m ∣ j.1), (((ζ⁻¹ : Circle) : ℂ) ^ j.1) *
            ⟪ψ, ((Q ^ j.1 : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ⟫_ℂ := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
        have hndvd : ¬ m ∣ j.1 := by simpa using hj
        rw [hinner_zero j.1 hndvd, mul_zero]
      rw [hfilt]
      refine Finset.sum_bij
        (fun (t : Fin q) _ ↦ (⟨m * t.1, by rw [hqr]; exact Nat.mul_lt_mul_of_pos_left t.2 hm_pos⟩ :
          Fin r))
        (fun t _ ↦ by simp)
        (fun t₁ _ t₂ _ h ↦ Fin.ext (Nat.eq_of_mul_eq_mul_left hm_pos (congrArg Fin.val h)))
        (fun j hj ↦ ?_) (fun t _ ↦ ?_) |>.symm
      · have hdvd : m ∣ j.1 := (Finset.mem_filter.mp hj).2
        obtain ⟨t, ht⟩ := hdvd
        have ht_lt : t < q := by
          have hj_lt : j.1 < m * q := hqr ▸ j.2
          rw [ht] at hj_lt
          exact Nat.lt_of_mul_lt_mul_left hj_lt
        exact ⟨⟨t, ht_lt⟩, Finset.mem_univ _, Fin.ext ht.symm⟩
      · rw [hQmt t.1, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
        simp [mul_pow, pow_mul, Circle.coe_mul, Circle.coe_pow]
    have hgeom : ∑ t : Fin q, (((ζ⁻¹ ^ m * β) ^ t.1 : Circle) : ℂ) =
        if ζ ^ m = β then (q : ℂ) else 0 := by
      let u : Circle := ζ⁻¹ ^ m * β
      have huq : u ^ q = 1 := by
        have hQm_q : ((Q ^ r : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ =
            ((β ^ q : Circle) : ℂ) • ψ := by rw [hqr, hQmt q]
        rw [hQr, unitaryOp_one_apply] at hQm_q
        have hne : ψ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hψ; norm_num at hψ
        have hβq : β ^ q = 1 := by
          have hsub : (((β ^ q : Circle) : ℂ) - 1) • ψ = 0 := by
            rw [sub_smul, one_smul, ← hQm_q, sub_self]
          exact Subtype.ext (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hne))
        simp only [u, mul_pow, ← pow_mul, ← hqr, inv_pow, hζr, inv_one, hβq, one_mul]
      by_cases hzm : ζ ^ m = β
      · simp [hzm, inv_pow]
      · simp only [hzm, ↓reduceIte]
        have hu_ne : (u : ℂ) ≠ 1 := by
          intro h
          apply hzm
          have hu1 : u = 1 := Subtype.ext h
          have h1 : ζ ^ m * u = ζ ^ m := by rw [hu1, mul_one]
          simp only [u, inv_pow, ← mul_assoc, mul_inv_cancel, one_mul] at h1
          exact h1.symm
        have hshift : (u : ℂ) * ∑ t : Fin q, ((u ^ t.1 : Circle) : ℂ) =
            ∑ t : Fin q, ((u ^ t.1 : Circle) : ℂ) := by
          rw [Finset.mul_sum]
          refine Fintype.sum_equiv (finSuccPerm hq_pos) _ _ fun t ↦ ?_
          rw [← Circle.coe_mul, ← pow_succ']
          by_cases h : t.1 + 1 < q
          · have hstep : (finSuccPerm hq_pos t).1 = t.1 + 1 := by simp [finSuccPerm, h]
            rw [hstep]
          · have ht : t.1 + 1 = q := by omega
            have hstep : (finSuccPerm hq_pos t).1 = 0 := by simp [finSuccPerm, h]
            rw [hstep, ht, huq, pow_zero]
        have hsub : ((u : ℂ) - 1) * ∑ t : Fin q, ((u ^ t.1 : Circle) : ℂ) = 0 := by
          linear_combination hshift
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hu_ne)
    rw [hgeom] at hsumC
    rw [hsumC] at hinner
    have hre := congrArg Complex.re hinner
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
    rw [hre]
    by_cases hzm : ζ ^ m = β
    · simp only [hzm, ↓reduceIte, hqr, Nat.cast_mul, mul_inv_rev]
      have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
      have hsimp : (q : ℂ)⁻¹ * (m : ℂ)⁻¹ * (q : ℂ) = (m : ℂ)⁻¹ := by field_simp [hq_ne]
      rw [hsimp]
      simp
    · simp [hzm]
  -- Step 6: Package the final statement for all `ζ` with `ζ ^ r = 1`
  refine ⟨hm_dvd_r, β, hQm_eig, fun ζ hζr ↦ ⟨?_, ?_⟩⟩
  · intro hzm
    change ζ ^ m = β at hzm
    have hnsq : ‖pauliSpectralProj Q r ζ ψ‖ ^ 2 = (m : ℝ)⁻¹ := by
      rw [hnorm_sq ζ hζr]; simp [hzm]
    let Sζ : Subgroup (UnitaryOp G) :=
      c.ker.map S.subtype ⊔ Subgroup.zpowers (phaseOp ζ⁻¹ * Q)
    let ψζ : EuclideanSpace ℂ G := ((Real.sqrt m : ℝ) : ℂ) • pauliSpectralProj Q r ζ ψ
    have hψζ_norm : ‖ψζ‖ = 1 := by
      have hsq : ‖ψζ‖ ^ 2 = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg m), mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg m), hnsq, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm_pos.ne')]
      nlinarith [norm_nonneg ψζ]
    have hψζ_fix : ∀ N ∈ Sζ, (N : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψζ = ψζ := by
      let fixSub : Subgroup (UnitaryOp G) :=
        { carrier := { N | (N : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψζ = ψζ }
          one_mem' := rfl
          mul_mem' := fun {A B} hA hB ↦ by
            change (A : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
              ((B : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψζ) = ψζ
            rw [hB, hA]
          inv_mem' := fun {A} hA ↦ by
            change ((A⁻¹ : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψζ = ψζ
            conv_lhs => rw [← hA]
            rw [← unitaryOp_mul_apply, inv_mul_cancel, unitaryOp_one_apply] }
      have hle : Sζ ≤ fixSub := by
        rw [sup_le_iff]
        refine ⟨?_, ?_⟩
        · rintro _ ⟨M, hM, rfl⟩
          change (M.1 : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψζ = ψζ
          have hQM : Q * M.1 = M.1 * Q :=
            (pauli_comm_iff_phase_eq_one ⟨Q, hQ⟩ ⟨M.1, hS.le_pauli M.2⟩).mpr
              (MonoidHom.mem_ker.mp hM)
          have hpow_comm : ∀ k : ℕ, M.1 * Q ^ k = Q ^ k * M.1 := fun k ↦
            (Commute.pow_right hQM.symm k)
          rw [map_smul]
          congr 1
          simp only [pauliSpectralProj, smul_apply, FunLike.coe_sum, Finset.sum_apply, map_smul,
            map_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← unitaryOp_mul_apply, hpow_comm j.1, unitaryOp_mul_apply, hfix M.1 M.2]
        · rw [Subgroup.zpowers_le]
          change ((phaseOp ζ⁻¹ * Q : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
            ψζ = ψζ
          rw [map_smul]
          congr 1
          rw [unitaryOp_mul_apply, pauliSpectralProj_eigen hr hQr hζr, map_smul, phaseOp_apply,
            smul_smul, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_smul]
      exact fun N hN ↦ hle hN
    have hSζ_pauli : Sζ ≤ pauliGroup G := by
      rw [sup_le_iff]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨M, _, rfl⟩; exact hS.le_pauli M.2
      · rw [Subgroup.zpowers_le]; exact (pauliGroup G).mul_mem (phaseOp_mem_pauliGroup _) hQ
    have hSζ_comm : ∀ A ∈ Sζ, ∀ B ∈ Sζ, A * B = B * A := by
      have hgen_comm : ∀ A ∈ (c.ker.map S.subtype : Set (UnitaryOp G)) ∪ {phaseOp ζ⁻¹ * Q},
          ∀ B ∈ (c.ker.map S.subtype : Set (UnitaryOp G)) ∪ {phaseOp ζ⁻¹ * Q}, A * B = B * A := by
        rintro A (⟨M₁, hM₁, rfl⟩ | rfl) B (⟨M₂, hM₂, rfl⟩ | rfl)
        · exact hS.comm M₁.1 M₁.2 M₂.1 M₂.2
        · have hQM : Q * M₁.1 = M₁.1 * Q :=
            (pauli_comm_iff_phase_eq_one ⟨Q, hQ⟩ ⟨M₁.1, hS.le_pauli M₁.2⟩).mpr
              (MonoidHom.mem_ker.mp hM₁)
          change M₁.1 * (phaseOp ζ⁻¹ * Q) = (phaseOp ζ⁻¹ * Q) * M₁.1
          rw [← mul_assoc, ← phaseOp_comm ζ⁻¹ M₁.1, mul_assoc, hQM.symm, ← mul_assoc]
        · have hQM : Q * M₂.1 = M₂.1 * Q :=
            (pauli_comm_iff_phase_eq_one ⟨Q, hQ⟩ ⟨M₂.1, hS.le_pauli M₂.2⟩).mpr
              (MonoidHom.mem_ker.mp hM₂)
          change (phaseOp ζ⁻¹ * Q) * M₂.1 = M₂.1 * (phaseOp ζ⁻¹ * Q)
          rw [mul_assoc, hQM, ← mul_assoc, phaseOp_comm ζ⁻¹ M₂.1, mul_assoc]
        · rfl
      have hSζ_eq : Sζ = Subgroup.closure ((c.ker.map S.subtype : Set (UnitaryOp G)) ∪
          {phaseOp ζ⁻¹ * Q}) := by
        dsimp only [Sζ]
        rw [Subgroup.closure_union, Subgroup.closure_eq, ← Subgroup.zpowers_eq_closure]
      intro A hA B hB
      rw [hSζ_eq] at hA hB
      induction hA using Subgroup.closure_induction with
      | mem x hx =>
        induction hB using Subgroup.closure_induction with
        | mem y hy => exact hgen_comm x hx y hy
        | one => simp
        | mul y₁ y₂ _ _ ih1 ih2 => rw [← mul_assoc, ih1, mul_assoc, ih2, ← mul_assoc]
        | inv y _ ih => exact (Commute.inv_right ih)
      | one => simp
      | mul x₁ x₂ _ _ ih1 ih2 => rw [mul_assoc, ih2, ← mul_assoc, ih1, mul_assoc]
      | inv x _ ih => exact (Commute.inv_left ih)
    have hSζ_phase : ∀ ω : Circle, phaseOp ω ∈ Sζ → ω = 1 := by
      intro ω hω
      have h1 := hψζ_fix (phaseOp ω) hω
      rw [phaseOp_apply] at h1
      have hne : ψζ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hψζ_norm; norm_num at hψζ_norm
      have h2 : ((ω : ℂ) - 1) • ψζ = 0 := by rw [sub_smul, one_smul, h1, sub_self]
      exact Subtype.ext (sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hne))
    have hcard_le : Nat.card Sζ ≤ Fintype.card G :=
      card_le_of_fixes_unit_vector hSζ_pauli hψζ_norm hψζ_fix
    have hcard_ge : Fintype.card G ≤ Nat.card Sζ := by
      have : Finite Sζ := finite_of_le_pauli_phase_eq_one hSζ_pauli hSζ_phase
      let : Fintype Sζ := Fintype.ofFinite Sζ
      let f : c.ker × Fin m → Sζ := fun p ↦
        ⟨p.1.1.1 * (phaseOp ζ⁻¹ * Q) ^ p.2.1,
          Sζ.mul_mem (Subgroup.mem_sup_left ⟨p.1.1, p.1.2, rfl⟩)
            (Subgroup.mem_sup_right (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _))⟩
      have hinj : Function.Injective f := by
        have hlt_contra : ∀ (M₁ M₂ : c.ker) (k₁ k₂ : Fin m),
            M₁.1.1 * (phaseOp ζ⁻¹ * Q) ^ k₁.1 = M₂.1.1 * (phaseOp ζ⁻¹ * Q) ^ k₂.1 →
            k₁.1 < k₂.1 → False := by
          intro M₁ M₂ k₁ k₂ hval hlt
          let d : ℕ := k₂.1 - k₁.1
          have hd_pos : 0 < d := by omega
          have hd_lt : d < m := by omega
          have hpow_in_S : (phaseOp ζ⁻¹ * Q) ^ d = M₂.1.1⁻¹ * M₁.1.1 := by
            have h1 : M₂.1.1⁻¹ * M₁.1.1 * (phaseOp ζ⁻¹ * Q) ^ k₁.1 =
                (phaseOp ζ⁻¹ * Q) ^ k₂.1 := by
              rw [mul_assoc, hval, ← mul_assoc, inv_mul_cancel, one_mul]
            have h2 : (phaseOp ζ⁻¹ * Q) ^ k₂.1 =
                (phaseOp ζ⁻¹ * Q) ^ d * (phaseOp ζ⁻¹ * Q) ^ k₁.1 := by
              rw [← pow_add, show d + k₁.1 = k₂.1 by omega]
            rw [h2] at h1
            exact (mul_right_cancel h1).symm
          have hcomm_d : ∀ N : S, Q ^ d * N.1 = N.1 * Q ^ d := by
            intro N
            have hmemS : (phaseOp ζ⁻¹ * Q) ^ d ∈ S := by
              rw [hpow_in_S]; exact S.mul_mem (S.inv_mem M₂.1.2) M₁.1.2
            have hcomm_p := hS.comm _ hmemS N.1 N.2
            have hpow_split : (phaseOp ζ⁻¹ * Q) ^ d = phaseOp (ζ⁻¹ ^ d) * Q ^ d := by
              rw [Commute.mul_pow (phaseOp_comm ζ⁻¹ Q)]
              congr 1
              induction d with
              | zero => simp
              | succ t ih => rw [pow_succ, pow_succ, ih, phaseOp_mul]
            rw [hpow_split, mul_assoc, ← mul_assoc N.1, ← phaseOp_comm (ζ⁻¹ ^ d) N.1, mul_assoc]
              at hcomm_p
            exact mul_left_cancel hcomm_p
          have hpow_c : ∀ x ∈ c.range, x ^ d = 1 := by
            rintro x ⟨N, rfl⟩
            have h1 := (hQpow_comm d N).symm.trans (hcomm_d N)
            have h2 : phaseOp ((c N) ^ d) * (N.1 * Q ^ d) = phaseOp 1 * (N.1 * Q ^ d) := by
              simpa using h1
            have h3 : phaseOp ((c N) ^ d) = (phaseOp 1 : UnitaryOp G) := mul_right_cancel h2
            have h4 := congrArg (fun U : UnitaryOp G ↦
              ((U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket (1 : G))).ofLp 1) h3
            simp only [phaseOp_apply_ofLp, ket_apply, ↓reduceIte, mul_one, Circle.coe_one] at h4
            exact Subtype.ext h4
          have hle := card_le_of_pow_eq_one_circle c.range hd_pos hpow_c
          omega
        rintro ⟨M₁, k₁⟩ ⟨M₂, k₂⟩ hEq
        have hval : M₁.1.1 * (phaseOp ζ⁻¹ * Q) ^ k₁.1 = M₂.1.1 * (phaseOp ζ⁻¹ * Q) ^ k₂.1 :=
          congrArg Subtype.val hEq
        have hk : k₁ = k₂ := by
          by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
          · exact hlt_contra M₁ M₂ k₁ k₂ hval hlt
          · exact hlt_contra M₂ M₁ k₂ k₁ hval.symm hlt
        subst hk
        have hM : M₁ = M₂ := Subtype.ext (Subtype.ext (mul_right_cancel hval))
        exact Prod.ext hM rfl
      have hquot : Nat.card (S ⧸ c.ker) = Nat.card c.range :=
        Nat.card_congr (QuotientGroup.quotientKerEquivRange c).toEquiv
      have hlag : Nat.card S = Nat.card (S ⧸ c.ker) * Nat.card c.ker :=
        Subgroup.card_eq_card_quotient_mul_card_subgroup c.ker
      have hcard_prod : Fintype.card (c.ker × Fin m) = Fintype.card G := by
        rw [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card]
        change Nat.card c.ker * Nat.card c.range = Fintype.card G
        rw [← hquot, mul_comm, ← hlag, hS.card_eq]
      rw [Nat.card_eq_fintype_card, ← hcard_prod]
      exact Fintype.card_le_of_injective f hinj
    exact ⟨hnsq, ⟨hSζ_pauli, hSζ_comm, hSζ_phase, le_antisymm hcard_le hcard_ge⟩, hψζ_norm, hψζ_fix⟩
  · intro hzm
    change ζ ^ m ≠ β at hzm
    have hnsq : ‖pauliSpectralProj Q r ζ ψ‖ ^ 2 = 0 := by
      rw [hnorm_sq ζ hζr]; simp [hzm]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq)

end Papers.arxiv_2402_13994
