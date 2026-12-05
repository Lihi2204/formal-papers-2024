module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialiang Tang, Jialin Zhang, Xiaoming Sun,
   "Quantum circuit synthesis with SQiSW", arXiv:2412.14828, https://arxiv.org/abs/2412.14828,
   DOI: https://doi.org/10.22331/q-2025-10-20-1889. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14828.KAK
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Qubit `SQiSW` Circuit Normal Forms and Obstruction Theory (`main.tex:361-409`)

Provides the circuit closure lemmas (`star` reversal and `SWAP` conjugation), 2-qubit normal forms
for circuits with `0`, `1`, and `2` `SQiSW` gates, the 1-`SQiSW` characterization (Lemma 3, part 1),
the Makhlin trace invariants of `sqisw * (S₀ ⊗ S₁) * sqisw`, the `W'` obstruction (Lemma 3, `⇒`),
the explicit quaternionic `SO(4)` extension from two orthonormal rows, and unit-quartic power-sum
uniqueness (used in `TwoQubitDecomp.lean` to complete Lemma 3 and Lemma 6).

## Main results

- `synthesizableBySQiSW_star`: circuit reversal preserves `SQiSW` count.
- `synthesizableBySQiSW_two_swap_conj`: `SWAP` conjugation preserves 2-qubit `SQiSW` count.
- `lemma_3_one_sqisw_iff`: `U` is synthesizable by `1` `SQiSW` gate iff `k(U) = (π/8, π/8, 0)`.
- `interactionCoeffs_mem_W'_of_two_sqisw_form`: every 2-`SQiSW` unitary has `k(U) ∈ W'`.
-/

public section

namespace Papers.arxiv_2412_14828

open Complex Matrix Cslib.Quantum
open scoped Real

private lemma ofReal_map_mul_tq (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    (A * B).map ((↑) : ℝ → ℂ) = A.map ((↑) : ℝ → ℂ) * B.map ((↑) : ℝ → ℂ) := by
  ext i j
  simp [Matrix.mul_apply]

private lemma ofReal_map_one_tq :
    (1 : Matrix (Fin 4) (Fin 4) ℝ).map ((↑) : ℝ → ℂ) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

/-- Matrix entries of `U : Gate 1` coincide with those of `gate1EquivUnitaryFin2 U`. -/
theorem gate1_apply_eq_fin2 (U : Gate 1) (y x : Fin 1 → Bool) :
    (U : Matrix _ _ ℂ) y x =
      (gate1EquivUnitaryFin2 U : Matrix (Fin 2) (Fin 2) ℂ) (bit1EquivFin2 y) (bit1EquivFin2 x) := by
  have hU : gate1OfFin2 (gate1EquivUnitaryFin2 U : Matrix (Fin 2) (Fin 2) ℂ)
      (gate1EquivUnitaryFin2 U).2 = U := by
    apply gate1EquivUnitaryFin2.injective
    apply Subtype.ext
    exact gate1EquivUnitaryFin2_gate1OfFin2 _ _
  conv_lhs => rw [← hU]
  exact gate1OfFin2_apply _ _ y x

/-- Matrix entries of `gate1EquivUnitaryFin2 U` expressed via `U`. -/
theorem gate1EquivUnitaryFin2_apply (U : Gate 1) (i j : Fin 2) :
    (gate1EquivUnitaryFin2 U : Matrix (Fin 2) (Fin 2) ℂ) i j =
      (U : Matrix _ _ ℂ) (bit1EquivFin2.symm i) (bit1EquivFin2.symm j) := by
  rw [gate1_apply_eq_fin2, bit1EquivFin2.apply_symm_apply, bit1EquivFin2.apply_symm_apply]

/-- Matrix entries of `U : Gate 2` coincide with those of `gate2EquivUnitaryFin4 U`. -/
theorem gate2_apply_eq_fin4 (U : Gate 2) (y x : Fin 2 → Bool) :
    (U : Matrix _ _ ℂ) y x =
      (gate2EquivUnitaryFin4 U : Matrix (Fin 4) (Fin 4) ℂ) (bit2EquivFin4 y) (bit2EquivFin4 x) := by
  have hU : gate2OfFin4 (gate2EquivUnitaryFin4 U : Matrix (Fin 4) (Fin 4) ℂ)
      (gate2EquivUnitaryFin4 U).2 = U := by
    apply gate2EquivUnitaryFin4.injective
    apply Subtype.ext
    exact gate2EquivUnitaryFin4_gate2OfFin4 _ _
  conv_lhs => rw [← hU]
  exact gate2OfFin4_apply _ _ y x

/-- Matrix entries of `gate2EquivUnitaryFin4 U` expressed via `U`. -/
theorem gate2EquivUnitaryFin4_apply (U : Gate 2) (i j : Fin 4) :
    (gate2EquivUnitaryFin4 U : Matrix (Fin 4) (Fin 4) ℂ) i j =
      (U : Matrix _ _ ℂ) (bit2EquivFin4.symm i) (bit2EquivFin4.symm j) := by
  rw [gate2_apply_eq_fin4, bit2EquivFin4.apply_symm_apply, bit2EquivFin4.apply_symm_apply]

/-- `gate1EquivUnitaryFin2` commutes with `star`. -/
theorem gate1EquivUnitaryFin2_star (U : Gate 1) :
    (gate1EquivUnitaryFin2 (star U) : Matrix (Fin 2) (Fin 2) ℂ) =
      star (gate1EquivUnitaryFin2 U : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  rw [gate1EquivUnitaryFin2_apply]
  change star ((U : Matrix _ _ ℂ) (bit1EquivFin2.symm j) (bit1EquivFin2.symm i)) =
    star ((gate1EquivUnitaryFin2 U : Matrix (Fin 2) (Fin 2) ℂ) j i)
  rw [gate1EquivUnitaryFin2_apply]

/-- `gate2EquivUnitaryFin4` commutes with `star`. -/
theorem gate2EquivUnitaryFin4_star (U : Gate 2) :
    (gate2EquivUnitaryFin4 (star U) : Matrix (Fin 4) (Fin 4) ℂ) =
      star (gate2EquivUnitaryFin4 U : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j
  rw [gate2EquivUnitaryFin4_apply]
  change star ((U : Matrix _ _ ℂ) (bit2EquivFin4.symm j) (bit2EquivFin4.symm i)) =
    star ((gate2EquivUnitaryFin4 U : Matrix (Fin 4) (Fin 4) ℂ) j i)
  rw [gate2EquivUnitaryFin4_apply]

/-! ### Circuit closure under adjoint (`star`), qubit swap, and 2-qubit normal forms -/

theorem place_star {m n : ℕ} (e : Fin m ↪ Fin n) (G : Gate m) :
    star (place e G) = place e (star G) := by
  apply Subtype.ext
  ext y x
  change star ((place e G : Matrix _ _ ℂ) x y) = (place e (star G) : Matrix _ _ ℂ) y x
  rw [place_apply, place_apply]
  have hiff : (∀ j, (¬∃ i, e i = j) → x j = y j) ↔ (∀ j, (¬∃ i, e i = j) → y j = x j) :=
    ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  rw [if_congr hiff rfl rfl]
  split_ifs
  · rfl
  · simp

theorem synthesizableBySQiSW_le {n k₁ k₂ : ℕ} {U : Gate n} (hk : k₁ ≤ k₂)
    (h : SynthesizableBySQiSW n k₁ U) : SynthesizableBySQiSW n k₂ U := by
  rw [synthesizableBySQiSW_iff] at h ⊢
  rcases h with ⟨C, hC, hcnt, hmat⟩
  exact ⟨C, hC, le_trans hcnt hk, hmat⟩

theorem synthesizableBySQiSW_sqisw_place {n : ℕ} (e : Fin 2 ↪ Fin n) :
    SynthesizableBySQiSW n 1 (place e sqisw) := by
  rw [synthesizableBySQiSW_iff]
  refine ⟨[⟨2, sqisw, e⟩], ?_, ?_, ?_⟩
  · rw [isSingleOrSQiSW_iff]
    intro g hg
    simp only [List.mem_singleton] at hg
    subst hg
    exact Or.inr ⟨rfl, rfl⟩
  · simp
  · simp [Circuit.matrix_cons, PlacedGate.matrix]

/-- **Circuit reversal preserves `SQiSW` count**: if `U : Gate n` is synthesizable by at most `k`
`SQiSW` gates, then so is `star U` (using Property 2, `star sqisw = (Z ⊗ I) · sqisw · (Z ⊗ I)`). -/
theorem synthesizableBySQiSW_star {n k : ℕ} {U : Gate n}
    (hU : SynthesizableBySQiSW n k U) : SynthesizableBySQiSW n k (star U) := by
  rw [synthesizableBySQiSW_iff] at hU
  rcases hU with ⟨C, hC, hcnt, rfl⟩
  suffices ∀ (D : Circuit n), IsSingleOrSQiSW D →
      SynthesizableBySQiSW n (sqiswCount D) (star (Circuit.matrix D)) from
    synthesizableBySQiSW_le hcnt (this C hC)
  intro D hD
  induction D with
  | nil =>
    simpa [Circuit.matrix_nil] using (synthesizableBySQiSW_one (n := n))
  | cons g rest ih =>
    rw [isSingleOrSQiSW_iff] at hD
    have hrest : IsSingleOrSQiSW rest := by
      rw [isSingleOrSQiSW_iff]
      intro x hx
      exact hD x (List.mem_cons_of_mem g hx)
    have hih := ih hrest
    rw [Circuit.matrix_cons, star_mul, sqiswCount_cons]
    rcases hD g List.mem_cons_self with h1 | ⟨h2, hsq⟩
    · rcases g with ⟨a, G, e⟩
      dsimp only at h1
      subst h1
      simp only [Nat.reduceEqDiff, ↓reduceIte, zero_add, PlacedGate.matrix, place_star]
      have hg : SynthesizableBySQiSW n 0 (place e (star G)) := by
        have hwire : e = wire1 (e 0) := by
          ext i; fin_cases i; simp [wire1_apply]
        rw [hwire]
        exact synthesizableBySQiSW_place_single (e 0) (star G)
      simpa using synthesizableBySQiSW_mul hg hih
    · rcases g with ⟨a, G, e⟩
      dsimp only at h2 hsq
      subst h2
      dsimp only at hsq
      subst hsq
      simp only [↓reduceIte, PlacedGate.matrix, place_star]
      have hsq1 : SynthesizableBySQiSW 2 1 (star sqisw) := by
        refine synthesizableBySQiSW_of_locallyEquiv property_2_conjTranspose_locallyEquiv ?_
        have hid : place (Function.Embedding.refl (Fin 2)) sqisw = sqisw := by
          apply Subtype.ext; ext y x; simp [place_apply, Function.comp_def]
        rw [← hid]
        exact synthesizableBySQiSW_sqisw_place (Function.Embedding.refl (Fin 2))
      have hg : SynthesizableBySQiSW n 1 (place e (star sqisw)) :=
        synthesizableBySQiSW_place e hsq1
      exact synthesizableBySQiSW_mul hg hih

/-- Conjugating a 2-qubit gate by `SWAP` equals placing it on `(1, 0)`. -/
theorem swap_conj_eq_place (G : Gate 2) :
    swap * G * swap = place (wire2 (1 : Fin 2) 0 (by decide)) G := by
  let e : Fin 2 ↪ Fin 2 := wire2 (1 : Fin 2) 0 (by decide)
  have he0 : e 0 = 1 := wire2_zero 1 0 (by decide)
  have he1 : e 1 = 0 := wire2_one 1 0 (by decide)
  have hinv : ∀ (z : Fin 2 → Bool), (z ∘ e) ∘ e = z := by
    intro z; funext i; fin_cases i <;> simp [Function.comp_apply, he0, he1]
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, place_apply]
  have hall : ∀ j : Fin 2, (¬∃ i : Fin 2, e i = j) → y j = x j := by
    intro j hj
    fin_cases j
    · exact absurd ⟨1, he1⟩ hj
    · exact absurd ⟨0, he0⟩ hj
  rw [ite_eq_left hall]
  have hsw : ∀ a b : Fin 2 → Bool,
      (swap : Matrix _ _ ℂ) a b = if b = a ∘ e then 1 else 0 := by
    intro a b
    rw [gate2_apply_eq_fin4, gate2EquivUnitaryFin4_swap, swapMatrix_apply]
    cases ha0 : a 0 <;> cases ha1 : a 1 <;> cases hb0 : b 0 <;> cases hb1 : b 1 <;>
      simp [bit2EquivFin4_apply, funext_iff, Fin.forall_fin_two, ha0, ha1, hb0, hb1, he0, he1]
  rw [Matrix.mul_apply, Finset.sum_eq_single (x ∘ e)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (y ∘ e)]
    · simp only [hsw y (y ∘ e), ↓reduceIte, one_mul, hsw (x ∘ e) x, hinv x, mul_one]; rfl
    · intro z _ hz
      simp only [hsw y z, hz, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ (y ∘ e)) h
  · intro z _ hz
    have hne : x ≠ z ∘ e := by
      intro hx
      apply hz
      rw [hx, hinv z]
    simp only [hsw z x, hne, ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_univ (x ∘ e)) h

/-- Conjugating a 2-qubit gate by `SWAP` preserves its `SQiSW` count (Property 2, item 2). -/
theorem synthesizableBySQiSW_two_swap_conj {k : ℕ} {U : Gate 2}
    (hU : SynthesizableBySQiSW 2 k U) : SynthesizableBySQiSW 2 k (swap * U * swap) := by
  rw [swap_conj_eq_place]
  exact synthesizableBySQiSW_place (wire2 1 0 (by decide)) hU

private lemma place_single_fin2 (e : Fin 1 ↪ Fin 2) (G : Gate 1) :
    ∃ A₀ A₁ : Gate 1, place e G = kroneckerGate A₀ A₁ := by
  have he : e = wire1 (e 0) := by ext i; fin_cases i; simp [wire1_apply]
  rw [he]
  generalize h0 : e 0 = q
  fin_cases q
  · refine ⟨G, 1, ?_⟩
    rw [kroneckerGate_eq_place_mul_place, map_one, mul_one]; rfl
  · refine ⟨1, G, ?_⟩
    rw [kroneckerGate_eq_place_mul_place, map_one, one_mul]; rfl

/-- Placing `sqisw` on any 2-wire embedding of `Fin 2` yields `sqisw` (Property 2, item 2). -/
theorem place_sqisw_fin2 (e : Fin 2 ↪ Fin 2) : place e sqisw = sqisw := by
  have hne : e 0 ≠ e 1 := fun h => by have := e.injective h; exact absurd this (by decide)
  have he : e = wire2 (e 0) (e 1) hne := by
    ext i; fin_cases i <;> simp [wire2_zero, wire2_one]
  rw [he]
  have hid : place (wire2 (0 : Fin 2) 1 (by decide)) sqisw = sqisw := by
    apply Subtype.ext; ext y x
    rw [place_apply]
    have hall : ∀ j : Fin 2, (¬∃ i : Fin 2, wire2 (0 : Fin 2) 1 (by decide) i = j) → y j = x j := by
      intro j hj; fin_cases j
      · exact absurd ⟨0, wire2_zero 0 1 (by decide)⟩ hj
      · exact absurd ⟨1, wire2_one 0 1 (by decide)⟩ hj
    rw [ite_eq_left hall]
    have hc : ∀ z : Fin 2 → Bool, z ∘ wire2 (0 : Fin 2) 1 (by decide) = z := by
      intro z; funext i; fin_cases i <;>
        simp [Function.comp_apply, wire2_zero, wire2_one]
    rw [hc, hc]
  generalize h0 : e 0 = q₀ at hne ⊢
  generalize h1 : e 1 = q₁ at hne ⊢
  fin_cases q₀ <;> fin_cases q₁
  · exact absurd rfl hne
  · exact hid
  · exact (place_sqisw_comm (0 : Fin 2) 1 (by decide)).trans hid
  · exact absurd rfl hne

/-- Normal form for 2-qubit `IsSingleOrSQiSW` circuits with `0`, `1`, or `2` `SQiSW` gates. -/
theorem circuit_fin2_normal_form (C : Circuit 2) (hC : IsSingleOrSQiSW C) :
    (sqiswCount C = 0 → ∃ A₀ A₁ : Gate 1, Circuit.matrix C = kroneckerGate A₀ A₁) ∧
    (sqiswCount C = 1 → LocallyEquiv (Circuit.matrix C) sqisw) ∧
    (sqiswCount C = 2 → ∃ B₀ B₁ : Gate 1,
      LocallyEquiv (Circuit.matrix C) (sqisw * kroneckerGate B₀ B₁ * sqisw)) := by
  induction C with
  | nil =>
    refine ⟨fun _ => ⟨1, 1, by simp [Circuit.matrix_nil, kroneckerGate_one]⟩,
      fun h => by simp at h, fun h => by simp at h⟩
  | cons g rest ih =>
    rw [isSingleOrSQiSW_iff] at hC
    have hrest : IsSingleOrSQiSW rest := by
      rw [isSingleOrSQiSW_iff]
      exact fun x hx => hC x (List.mem_cons_of_mem g hx)
    obtain ⟨ih0, ih1, ih2⟩ := ih hrest
    rw [Circuit.matrix_cons, sqiswCount_cons]
    rcases hC g List.mem_cons_self with h1 | ⟨h2, hsq⟩
    · rcases g with ⟨a, G, e⟩
      dsimp only at h1; subst h1
      simp only [Nat.reduceEqDiff, ↓reduceIte, zero_add, PlacedGate.matrix]
      obtain ⟨P₀, P₁, hP⟩ := place_single_fin2 e G
      rw [hP]
      have hmul_loc : ∀ V, LocallyEquiv (V * kroneckerGate P₀ P₁) V := fun V =>
        (locallyEquiv_iff _ _).mpr ⟨1, 1, P₀, P₁, by simp [kroneckerGate_one]⟩
      refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
      · obtain ⟨A₀, A₁, hA⟩ := ih0 hc
        exact ⟨A₀ * P₀, A₁ * P₁, by rw [hA, kroneckerGate_mul]⟩
      · exact locallyEquiv_trans (hmul_loc _) (ih1 hc)
      · obtain ⟨B₀, B₁, hB⟩ := ih2 hc
        exact ⟨B₀, B₁, locallyEquiv_trans (hmul_loc _) hB⟩
    · rcases g with ⟨a, G, e⟩
      dsimp only at h2 hsq; subst h2; dsimp only at hsq; subst hsq
      simp only [↓reduceIte, PlacedGate.matrix, place_sqisw_fin2]
      refine ⟨fun hc => by omega, fun hc => ?_, fun hc => ?_⟩
      · obtain ⟨A₀, A₁, hA⟩ := ih0 (by omega)
        rw [hA, locallyEquiv_iff]
        exact ⟨A₀, A₁, 1, 1, by simp [kroneckerGate_one]⟩
      · obtain ⟨A₀, A₁, B₀, B₁, hAB⟩ := (locallyEquiv_iff _ _).mp (ih1 (by omega))
        refine ⟨B₀, B₁, (locallyEquiv_iff _ _).mpr ⟨A₀, A₁, 1, 1, ?_⟩⟩
        rw [hAB, kroneckerGate_one, mul_one]
        simp only [mul_assoc]

/-! ### Lemma 3, Part 1: 1-`SQiSW` characterization (`main.tex:402-403`) -/

/-- **Lemma 3 (1-`SQiSW` characterization, `main.tex:402-403`)**: A 2-qubit gate `U` can be
synthesized by exactly `1` `SQiSW` gate (up to single-qubit gates) if and only if its Weyl chamber
interaction coefficients are `(π/8, π/8, 0)`. -/
theorem lemma_3_one_sqisw_iff (U : Gate 2) :
    SynthesizableByExactSQiSW 2 1 U ↔ interactionCoeffs U = (Real.pi / 8, Real.pi / 8, 0) := by
  constructor
  · intro hU
    rw [synthesizableByExactSQiSW_iff] at hU
    rcases hU with ⟨C, hC, hcnt, rfl⟩
    have hloc := (circuit_fin2_normal_form C hC).2.1 hcnt
    rw [(locallyEquiv_iff_interactionCoeffs_eq _ _).mp hloc, interactionCoeffs_sqisw]
  · intro hk
    have hloc : LocallyEquiv U sqisw := by
      rw [locallyEquiv_iff_interactionCoeffs_eq, hk, interactionCoeffs_sqisw]
    rcases (locallyEquiv_iff _ _).mp hloc with ⟨A₀, A₁, B₀, B₁, rfl⟩
    rw [synthesizableByExactSQiSW_iff]
    let C : Circuit 2 :=
      [⟨1, B₁, wire1 1⟩, ⟨1, B₀, wire1 0⟩, ⟨2, sqisw, wire2 0 1 (by decide)⟩,
        ⟨1, A₁, wire1 1⟩, ⟨1, A₀, wire1 0⟩]
    refine ⟨C, ?_, ?_, ?_⟩
    · rw [isSingleOrSQiSW_iff]
      intro g hg
      simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
    · simp [C]
    · simp only [C, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix,
        place_sqisw_fin2]
      rw [kroneckerGate_eq_place_mul_place A₀ A₁, kroneckerGate_eq_place_mul_place B₀ B₁]
      simp only [mul_assoc]

/-! ### Makhlin trace invariants of `sqisw * (S₀ ⊗ S₁) * sqisw` -/

private lemma magicDiag_sqisw_sq :
    magicDiag (Real.pi / 8, Real.pi / 8, 0) * magicDiag (Real.pi / 8, Real.pi / 8, 0) =
      Matrix.diagonal ![1, I, -I, 1] := by
  have h1 : I * (↑Real.pi / 8 + ↑Real.pi / 8) + I * (↑Real.pi / 8 + ↑Real.pi / 8) =
      ((Real.pi / 2 : ℝ) : ℂ) * I := by push_cast; ring
  have h2 : I * (-(↑Real.pi / 8) - ↑Real.pi / 8) + I * (-(↑Real.pi / 8) - ↑Real.pi / 8) =
      -((Real.pi / 2 : ℝ) : ℂ) * I := by push_cast; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [magicDiag_eq, ← Complex.exp_add, magicAngles_zero, magicAngles_one, magicAngles_two,
      magicAngles_three, h1, h2, Complex.exp_pi_div_two_mul_I, Complex.exp_neg, neg_mul]

private lemma star_magicQ_mul_sqisw_mul_magicQ :
    star magicQ * sqiswMatrix * magicQ = magicDiag (Real.pi / 8, Real.pi / 8, 0) := by
  have hsq : sqiswMatrix = canonicalMatrix (Real.pi / 8, Real.pi / 8, 0) := by
    have h := congrArg (fun X => (gate2EquivUnitaryFin4 X : Matrix (Fin 4) (Fin 4) ℂ))
      canonicalGate_sqisw
    simpa [gate2EquivUnitaryFin4_canonicalGate, gate2EquivUnitaryFin4_sqisw] using h.symm
  rw [hsq, canonicalMatrix_eq_magicQ_mul_magicDiag]
  calc
    star magicQ * (magicQ * magicDiag (Real.pi / 8, Real.pi / 8, 0) * star magicQ) * magicQ
        = (star magicQ * magicQ) * magicDiag (Real.pi / 8, Real.pi / 8, 0) *
            (star magicQ * magicQ) := by simp only [Matrix.mul_assoc]
    _ = magicDiag (Real.pi / 8, Real.pi / 8, 0) := by
          rw [star_magicQ_mul_magicQ, one_mul, mul_one]

/-- Explicit Makhlin trace formulas for `V = sqisw * (S₀ ⊗ S₁) * sqisw` (`Sᵢ ∈ SU(2)`) in terms of
rows 1 and 2 (`u` and `v`) of the orthogonal matrix `O ∈ SO(4)` representing `S₀ ⊗ S₁` in the magic
basis. -/
theorem makhlin_two_sqisw_invariants {O : Matrix (Fin 4) (Fin 4) ℝ}
    (hO : O ∈ specialOrthogonalGroup (Fin 4) ℝ)
    {S₀ S₁ : Matrix (Fin 2) (Fin 2) ℂ}
    (hOS : star magicQ * kronFin2 S₀ S₁ * magicQ = O.map ((↑) : ℝ → ℂ)) :
    let M := makhlinMatrix (sqiswMatrix * kronFin2 S₀ S₁ * sqiswMatrix)
    let u : Fin 4 → ℝ := fun j => O 1 j
    let v : Fin 4 → ℝ := fun j => O 2 j
    M.trace.re = 2 * (u 2 ^ 2 + v 1 ^ 2) ∧
    M.trace.im = 2 * (v 2 ^ 2 - u 1 ^ 2) ∧
    ((M.trace ^ 2 - (M ^ 2).trace) / 2).re =
      2 - 4 * (u 1 ^ 2 + v 2 ^ 2) + 4 * (u 1 * v 2 - u 2 * v 1) ^ 2 := by
  let D := magicDiag (Real.pi / 8, Real.pi / 8, 0)
  let J : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![1, I, -I, 1]
  let OC : Matrix (Fin 4) (Fin 4) ℂ := O.map ((↑) : ℝ → ℂ)
  let P : Matrix (Fin 4) (Fin 4) ℂ := OCᵀ * J * OC
  let K : Matrix (Fin 4) (Fin 4) ℂ := P * J
  let u : Fin 4 → ℝ := fun j => O 1 j
  let v : Fin 4 → ℝ := fun j => O 2 j
  have hDD : D * D = J := magicDiag_sqisw_sq
  have hD_u : D ∈ unitaryGroup (Fin 4) ℂ := by
    rw [mem_unitaryGroup_iff]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [D, magicDiag_eq, Matrix.mul_apply, Matrix.diagonal_apply, star_apply,
        Matrix.one_apply_eq]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
        have h0 : I * (magicAngles (Real.pi / 8, Real.pi / 8, 0) i : ℂ) +
            (starRingEnd ℂ) (I * (magicAngles (Real.pi / 8, Real.pi / 8, 0) i : ℂ)) = 0 := by
          simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
        rw [h0, Complex.exp_zero]
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ i) h
    · simp only [D, magicDiag_eq, Matrix.mul_apply, Matrix.diagonal_apply, star_apply,
        Matrix.one_apply_ne hij]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : i = k
      · subst h1; simp [Ne.symm hij]
      · simp [h1]
  have hDsD : star D * D = 1 := mem_unitaryGroup_iff'.mp hD_u
  have hDDs : D * star D = 1 := mem_unitaryGroup_iff.mp hD_u
  have hM_sim : makhlinMatrix (sqiswMatrix * kronFin2 S₀ S₁ * sqiswMatrix) = D * K * star D := by
    have hVQ :
        star magicQ * (sqiswMatrix * kronFin2 S₀ S₁ * sqiswMatrix) * magicQ = D * OC * D := by
      have h1 : star magicQ * sqiswMatrix * magicQ = D := star_magicQ_mul_sqisw_mul_magicQ
      calc
        star magicQ * (sqiswMatrix * kronFin2 S₀ S₁ * sqiswMatrix) * magicQ
            = star magicQ * sqiswMatrix * (magicQ * star magicQ) * kronFin2 S₀ S₁ *
                (magicQ * star magicQ) * sqiswMatrix * magicQ := by
              rw [magicQ_mul_star_magicQ]; simp only [mul_one, Matrix.mul_assoc]
        _ = (star magicQ * sqiswMatrix * magicQ) * (star magicQ * kronFin2 S₀ S₁ * magicQ) *
              (star magicQ * sqiswMatrix * magicQ) := by simp only [Matrix.mul_assoc]
        _ = D * OC * D := by rw [h1, hOS]
    have hDt : Dᵀ = D := by simp [D, magicDiag_eq]
    rw [makhlinMatrix_eq, hVQ, Matrix.transpose_mul, Matrix.transpose_mul, hDt]
    calc
      D * (OCᵀ * D) * (D * OC * D) = D * (OCᵀ * (D * D) * OC) * D := by simp only [Matrix.mul_assoc]
      _ = D * P * (D * (D * star D)) := by rw [hDD, hDDs, mul_one]
      _ = D * (P * (D * D)) * star D := by simp only [Matrix.mul_assoc]
      _ = D * K * star D := by rw [hDD]
  have htrM : (makhlinMatrix (sqiswMatrix * kronFin2 S₀ S₁ * sqiswMatrix)).trace = K.trace := by
    rw [hM_sim, Matrix.trace_mul_cycle, hDsD, one_mul]
  have htrM2 :
      ((makhlinMatrix (sqiswMatrix * kronFin2 S₀ S₁ * sqiswMatrix)) ^ 2).trace = (K ^ 2).trace := by
    rw [hM_sim, sq, sq]
    have hsq : (D * K * star D) * (D * K * star D) = D * (K * K) * star D := by
      calc
        D * K * star D * (D * K * star D) = D * K * (star D * D) * K * star D := by
          simp only [Matrix.mul_assoc]
        _ = D * (K * K) * star D := by rw [hDsD, mul_one]; simp only [Matrix.mul_assoc]
    rw [hsq, Matrix.trace_mul_cycle, hDsD, one_mul]
  have hOT_O : Oᵀ * O = 1 := (mem_orthogonalGroup_iff' (Fin 4) ℝ).mp hO.1
  have hO_OT : O * Oᵀ = 1 := (mem_orthogonalGroup_iff (Fin 4) ℝ).mp hO.1
  have hu_norm : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 1 := by
    have h := congrFun (congrFun hO_OT 1) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.one_apply_eq] at h
    dsimp only [u]; linarith
  have hv_norm : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 1 := by
    have h := congrFun (congrFun hO_OT 2) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.one_apply_eq] at h
    dsimp only [v]; linarith
  have huv_orth : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 = 0 := by
    have h := congrFun (congrFun hO_OT 1) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.one_apply_ne (by decide : (1 : Fin 4) ≠ 2)] at h
    dsimp only [u, v]; linarith
  have hP_entry (a b : Fin 4) :
      P a b = (if a = b then (1 : ℂ) else 0) +
        (I - 1) * (u a : ℂ) * (u b : ℂ) + (-I - 1) * (v a : ℂ) * (v b : ℂ) := by
    have hot : ∑ r : Fin 4, (O r a : ℂ) * (O r b : ℂ) = if a = b then 1 else 0 := by
      have h := congrFun (congrFun hOT_O a) b
      have hC := congrArg ((↑) : ℝ → ℂ) h
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Complex.ofReal_sum,
        Complex.ofReal_mul] at hC
      by_cases hab : a = b
      · subst hab; simpa using hC
      · simpa [Matrix.one_apply_ne hab, hab] using hC
    have hPab : P a b = ∑ r : Fin 4, (O r a : ℂ) * (![1, I, -I, 1] r) * (O r b : ℂ) := by
      simp only [P, OC, J, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
        Matrix.diagonal_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single r]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ r) h
    rw [hPab, ← hot, Fin.sum_univ_four, Fin.sum_univ_four]
    dsimp only [u, v]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hK_tr : K.trace = ((2 * (u 2 ^ 2 + v 1 ^ 2) : ℝ) : ℂ) +
      I * ((2 * (v 2 ^ 2 - u 1 ^ 2) : ℝ) : ℂ) := by
    have htr : K.trace = ∑ a : Fin 4, P a a * (![1, I, -I, 1] a) := by
      simp only [K, J, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [htr, Fin.sum_univ_four]
    simp only [hP_entry, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have huC : (u 0 : ℂ) ^ 2 + (u 1 : ℂ) ^ 2 + (u 2 : ℂ) ^ 2 + (u 3 : ℂ) ^ 2 = 1 := by
      exact_mod_cast hu_norm
    have hvC : (v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2 + (v 2 : ℂ) ^ 2 + (v 3 : ℂ) ^ 2 = 1 := by
      exact_mod_cast hv_norm
    push_cast
    linear_combination (I - 1) * huC + (-I - 1) * hvC +
      ((u 1 : ℂ) ^ 2 - (v 1 : ℂ) ^ 2 - (u 2 : ℂ) ^ 2 + (v 2 : ℂ) ^ 2) * I_sq
  have hK2_tr_re : ((K ^ 2).trace).re =
      -4 + 8 * (u 1 ^ 2 + v 2 ^ 2) - 4 * (u 1 ^ 4 - u 2 ^ 4) +
        4 * (v 1 ^ 4 - v 2 ^ 4) + 16 * u 1 * v 1 * u 2 * v 2 := by
    let jv : Fin 4 → ℂ := ![1, I, -I, 1]
    have hK2 : (K ^ 2).trace = ∑ a : Fin 4, ∑ b : Fin 4, (P a b) ^ 2 * jv a * jv b := by
      have hKab (a b : Fin 4) : K a b = P a b * jv b := by
        simp only [K, J, jv, Matrix.mul_apply, Matrix.diagonal_apply]
        rw [Finset.sum_eq_single b]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ b) h
      have hPsym (a b : Fin 4) : P b a = P a b := by
        rw [hP_entry, hP_entry]
        by_cases h : a = b
        · subst h; ring
        · simp only [h, Ne.symm h, ↓reduceIte]; ring
      simp only [sq, Matrix.trace, Matrix.diag, Matrix.mul_apply, hKab]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hPsym]; ring
    let U₁ : ℂ := ∑ a : Fin 4, (u a : ℂ) ^ 2 * jv a
    let V₁ : ℂ := ∑ a : Fin 4, (v a : ℂ) ^ 2 * jv a
    let W₁ : ℂ := ∑ a : Fin 4, (u a : ℂ) * (v a : ℂ) * jv a
    have hsum_j2 : ∑ a : Fin 4, jv a ^ 2 = 0 := by
      rw [Fin.sum_univ_four]
      simp only [jv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination 2 * I_sq
    have hsum_u2j2 : ∑ a : Fin 4, (u a : ℂ) ^ 2 * jv a ^ 2 =
        ((1 - 2 * u 1 ^ 2 - 2 * u 2 ^ 2 : ℝ) : ℂ) := by
      rw [Fin.sum_univ_four]
      simp only [jv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have huC : (u 0 : ℂ) ^ 2 + (u 1 : ℂ) ^ 2 + (u 2 : ℂ) ^ 2 + (u 3 : ℂ) ^ 2 = 1 := by
        exact_mod_cast hu_norm
      push_cast
      linear_combination huC + ((u 1 : ℂ) ^ 2 + (u 2 : ℂ) ^ 2) * I_sq
    have hsum_v2j2 : ∑ a : Fin 4, (v a : ℂ) ^ 2 * jv a ^ 2 =
        ((1 - 2 * v 1 ^ 2 - 2 * v 2 ^ 2 : ℝ) : ℂ) := by
      rw [Fin.sum_univ_four]
      simp only [jv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hvC : (v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2 + (v 2 : ℂ) ^ 2 + (v 3 : ℂ) ^ 2 = 1 := by
        exact_mod_cast hv_norm
      push_cast
      linear_combination hvC + ((v 1 : ℂ) ^ 2 + (v 2 : ℂ) ^ 2) * I_sq
    have hU₁ : U₁ = ((1 - u 1 ^ 2 - u 2 ^ 2 : ℝ) : ℂ) + I * ((u 1 ^ 2 - u 2 ^ 2 : ℝ) : ℂ) := by
      dsimp only [U₁]
      rw [Fin.sum_univ_four]
      simp only [jv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have huC : (u 0 : ℂ) ^ 2 + (u 1 : ℂ) ^ 2 + (u 2 : ℂ) ^ 2 + (u 3 : ℂ) ^ 2 = 1 := by
        exact_mod_cast hu_norm
      push_cast; linear_combination huC
    have hV₁ : V₁ = ((1 - v 1 ^ 2 - v 2 ^ 2 : ℝ) : ℂ) + I * ((v 1 ^ 2 - v 2 ^ 2 : ℝ) : ℂ) := by
      dsimp only [V₁]
      rw [Fin.sum_univ_four]
      simp only [jv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hvC : (v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2 + (v 2 : ℂ) ^ 2 + (v 3 : ℂ) ^ 2 = 1 := by
        exact_mod_cast hv_norm
      push_cast; linear_combination hvC
    have hW₁ : W₁ = ((-(u 1 * v 1 + u 2 * v 2) : ℝ) : ℂ) +
        I * ((u 1 * v 1 - u 2 * v 2 : ℝ) : ℂ) := by
      dsimp only [W₁]
      rw [Fin.sum_univ_four]
      simp only [jv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have huvC : (u 0 : ℂ) * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 = 0 := by
        exact_mod_cast huv_orth
      push_cast; linear_combination huvC
    have hK2_factor : (K ^ 2).trace =
        (∑ a : Fin 4, jv a ^ 2) +
        2 * (I - 1) * (∑ a : Fin 4, (u a : ℂ) ^ 2 * jv a ^ 2) +
        2 * (-I - 1) * (∑ a : Fin 4, (v a : ℂ) ^ 2 * jv a ^ 2) +
        (I - 1) ^ 2 * U₁ ^ 2 +
        2 * (I - 1) * (-I - 1) * W₁ ^ 2 +
        (-I - 1) ^ 2 * V₁ ^ 2 := by
      rw [hK2]
      have hterm (a b : Fin 4) : (P a b) ^ 2 * jv a * jv b =
          (if a = b then jv a ^ 2 else 0) +
          (if a = b then (2 * (I - 1)) * ((u a : ℂ) ^ 2 * jv a ^ 2) else 0) +
          (if a = b then (2 * (-I - 1)) * ((v a : ℂ) ^ 2 * jv a ^ 2) else 0) +
          (I - 1) ^ 2 * ((u a : ℂ) ^ 2 * jv a) * ((u b : ℂ) ^ 2 * jv b) +
          2 * (I - 1) * (-I - 1) * ((u a : ℂ) * (v a : ℂ) * jv a) *
            ((u b : ℂ) * (v b : ℂ) * jv b) +
          (-I - 1) ^ 2 * ((v a : ℂ) ^ 2 * jv a) * ((v b : ℂ) ^ 2 * jv b) := by
        rw [hP_entry]
        by_cases h : a = b
        · subst h; simp only [↓reduceIte]; ring
        · simp only [h, ↓reduceIte]; ring
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      simp only [← Finset.mul_sum, ← Finset.sum_mul, U₁, V₁, W₁, sq]
      ring
    rw [hK2_factor, hsum_j2, hsum_u2j2, hsum_v2j2, hU₁, hV₁, hW₁]
    simp only [zero_add, add_re, mul_re, sub_re, neg_re, ofReal_re, I_re, one_re, add_im, mul_im,
      sub_im, neg_im, ofReal_im, I_im, one_im, re_ofNat, im_ofNat, pow_two]
    ring
  dsimp only
  rw [htrM, htrM2]
  refine ⟨?_, ?_, ?_⟩
  · rw [hK_tr]
    simp only [add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, one_mul, sub_zero,
      add_zero]
    rfl
  · rw [hK_tr]
    simp only [add_im, ofReal_im, mul_im, I_re, zero_mul, I_im, ofReal_re, one_mul, zero_add]
    rfl
  · have hK_sq_re : (K.trace ^ 2).re =
        4 * (u 2 ^ 2 + v 1 ^ 2) ^ 2 - 4 * (v 2 ^ 2 - u 1 ^ 2) ^ 2 := by
      rw [hK_tr]
      simp only [pow_two, mul_re, add_re, ofReal_re, I_re, ofReal_im, I_im, add_im, mul_im]
      ring
    simp only [div_ofNat_re, sub_re, hK_sq_re, hK2_tr_re]
    ring

/-! ### Lemma 3, Part 2a: Obstruction (`≤ 2 SQiSW` implies `k(U) ∈ W'`) -/

/-- Exact trigonometric identity tying the Makhlin invariant gap to the `W'` inequality
`x ≥ y + |z|`. -/
theorem trig_obstruction_identity (x y z : ℝ) :
    2 + 2 * (Real.cos (4 * x) + Real.cos (4 * y) + Real.cos (4 * z)) -
      8 * Real.cos (2 * x) * Real.cos (2 * y) * Real.cos (2 * z) =
      16 * Real.sin (x + y + z) * Real.sin (x + y - z) *
        Real.sin (x - y + z) * Real.sin (x - y - z) := by
  have h1 : 2 * Real.sin (x + y + z) * Real.sin (x + y - z) =
      Real.cos (2 * z) - Real.cos (2 * x + 2 * y) := by
    have h := Real.cos_sub (x + y + z) (x + y - z)
    have h' := Real.cos_add (x + y + z) (x + y - z)
    have ha : x + y + z - (x + y - z) = 2 * z := by ring
    have hb : x + y + z + (x + y - z) = 2 * x + 2 * y := by ring
    rw [ha] at h; rw [hb] at h'; linarith
  have h2 : 2 * Real.sin (x - y + z) * Real.sin (x - y - z) =
      Real.cos (2 * z) - Real.cos (2 * x - 2 * y) := by
    have h := Real.cos_sub (x - y + z) (x - y - z)
    have h' := Real.cos_add (x - y + z) (x - y - z)
    have ha : x - y + z - (x - y - z) = 2 * z := by ring
    have hb : x - y + z + (x - y - z) = 2 * x - 2 * y := by ring
    rw [ha] at h; rw [hb] at h'; linarith
  have hprod : 16 * Real.sin (x + y + z) * Real.sin (x + y - z) *
      Real.sin (x - y + z) * Real.sin (x - y - z) =
      4 * (Real.cos (2 * z) - Real.cos (2 * x + 2 * y)) *
        (Real.cos (2 * z) - Real.cos (2 * x - 2 * y)) := by
    calc
      16 * Real.sin (x + y + z) * Real.sin (x + y - z) *
          Real.sin (x - y + z) * Real.sin (x - y - z)
          = 4 * (2 * Real.sin (x + y + z) * Real.sin (x + y - z)) *
              (2 * Real.sin (x - y + z) * Real.sin (x - y - z)) := by ring
      _ = 4 * (Real.cos (2 * z) - Real.cos (2 * x + 2 * y)) *
            (Real.cos (2 * z) - Real.cos (2 * x - 2 * y)) := by rw [h1, h2]
  have c4 (t : ℝ) : Real.cos (4 * t) = 2 * Real.cos (2 * t) ^ 2 - 1 := by
    have : 4 * t = 2 * (2 * t) := by ring
    rw [this, Real.cos_two_mul]
  have sx2 : Real.sin (2 * x) ^ 2 = 1 - Real.cos (2 * x) ^ 2 := Real.sin_sq (2 * x)
  have sy2 : Real.sin (2 * y) ^ 2 = 1 - Real.cos (2 * y) ^ 2 := Real.sin_sq (2 * y)
  rw [hprod, c4 x, c4 y, c4 z, Real.cos_add, Real.cos_sub]
  linear_combination 4 * Real.sin (2 * y) ^ 2 * sx2 + 4 * (1 - Real.cos (2 * x) ^ 2) * sy2

/-- Every matrix `X ∈ U(2)` factors as `e^{iθ} • Y` with `Y ∈ SU(2)`. -/
theorem factor_u2_phase (X : Matrix (Fin 2) (Fin 2) ℂ) (hX : X ∈ unitaryGroup (Fin 2) ℂ) :
    ∃ (θ : ℝ) (Y : Matrix (Fin 2) (Fin 2) ℂ),
      Y ∈ specialUnitaryGroup (Fin 2) ℂ ∧ X = Complex.exp (I * (θ : ℂ)) • Y := by
  have hdn : ‖X.det‖ = 1 := by
    have h := congrArg Matrix.det (mem_unitaryGroup_iff.mp hX)
    rw [Matrix.det_mul, Matrix.det_one] at h
    have hst : (star X).det = star X.det := by
      rw [star_eq_conjTranspose, Matrix.det_conjTranspose]
    rw [hst] at h
    have hns : ‖X.det‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re h
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re,
        Complex.one_re] at hre
      exact hre
    nlinarith [norm_nonneg X.det]
  have hd_ne : X.det ≠ 0 := fun h0 => by simp [h0] at hdn
  let θ : ℝ := Complex.arg X.det / 2
  let Y : Matrix (Fin 2) (Fin 2) ℂ := Complex.exp (-(I * (θ : ℂ))) • X
  have hnorm_e (r : ℝ) :
      Complex.exp (-(I * (r : ℂ))) * star (Complex.exp (-(I * (r : ℂ)))) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    have h0 : -(I * (r : ℂ)) + (starRingEnd ℂ) (-(I * (r : ℂ))) = 0 := by
      simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
    rw [h0, Complex.exp_zero]
  refine ⟨θ, Y, mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [mem_unitaryGroup_iff]
    dsimp only [Y]
    rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hnorm_e, one_smul,
      mem_unitaryGroup_iff.mp hX]
  · dsimp only [Y]
    rw [Matrix.det_smul, Fintype.card_fin, ← Complex.exp_nat_mul]
    have harg : Complex.exp (I * (Complex.arg X.det : ℂ)) = X.det := by
      have h := Complex.norm_mul_exp_arg_mul_I X.det
      rw [hdn, Complex.ofReal_one, one_mul, mul_comm] at h
      exact h
    have h2 : (2 : ℕ) * -(I * (θ : ℂ)) = -(I * (Complex.arg X.det : ℂ)) := by
      dsimp only [θ]; push_cast; ring
    rw [h2, Complex.exp_neg, harg, inv_mul_cancel₀ hd_ne]
  · dsimp only [Y]
    rw [smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]

/-- Every 2-`SQiSW` unitary `sqisw * (B₀ ⊗ B₁) * sqisw` has interaction coefficients in `W'`. -/
theorem interactionCoeffs_mem_W'_of_two_sqisw_form (B₀ B₁ : Gate 1) :
    interactionCoeffs (sqisw * kroneckerGate B₀ B₁ * sqisw) ∈ WeylChamberTwoSQiSW := by
  obtain ⟨θ₀, S₀, hS₀, hB₀⟩ := factor_u2_phase
    (gate1EquivUnitaryFin2 B₀ : Matrix (Fin 2) (Fin 2) ℂ) (gate1EquivUnitaryFin2 B₀).2
  obtain ⟨θ₁, S₁, hS₁, hB₁⟩ := factor_u2_phase
    (gate1EquivUnitaryFin2 B₁ : Matrix (Fin 2) (Fin 2) ℂ) (gate1EquivUnitaryFin2 B₁).2
  let S₀g : Gate 1 := gate1OfFin2 S₀ (specialUnitaryGroup_le_unitaryGroup hS₀)
  let S₁g : Gate 1 := gate1OfFin2 S₁ (specialUnitaryGroup_le_unitaryGroup hS₁)
  have h11 : kronFin2 (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [kronFin2_apply]
  have hloc : LocallyEquiv (sqisw * kroneckerGate B₀ B₁ * sqisw)
      (sqisw * kroneckerGate S₀g S₁g * sqisw) := by
    rw [locallyEquiv_iff]
    refine ⟨gatePhase (θ₀ + θ₁), 1, 1, 1, ?_⟩
    apply gate2EquivUnitaryFin4.injective
    apply Subtype.ext
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
      Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul,
      Submonoid.coe_mul, Submonoid.coe_mul,
      gate2EquivUnitaryFin4_kroneckerGate, gate2EquivUnitaryFin4_kroneckerGate,
      gate2EquivUnitaryFin4_kroneckerGate, gate2EquivUnitaryFin4_kroneckerGate,
      map_one, Submonoid.coe_one, gate1EquivUnitaryFin2_gatePhase,
      gate1EquivUnitaryFin2_gate1OfFin2, gate1EquivUnitaryFin2_gate1OfFin2,
      hB₀, hB₁, h11, mul_one]
    have hph : kronFin2 (matPhase (θ₀ + θ₁)) 1 =
        Complex.exp (I * ((θ₀ + θ₁ : ℝ) : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [kronFin2_apply, matPhase_apply]
    have hsm : kronFin2 (Complex.exp (I * (θ₀ : ℂ)) • S₀) (Complex.exp (I * (θ₁ : ℂ)) • S₁) =
        Complex.exp (I * ((θ₀ + θ₁ : ℝ) : ℂ)) • kronFin2 S₀ S₁ := by
      ext i j
      simp only [kronFin2_apply, Matrix.smul_apply, smul_eq_mul]
      rw [show I * ((θ₀ + θ₁ : ℝ) : ℂ) = I * (θ₀ : ℂ) + I * (θ₁ : ℂ) by push_cast; ring,
        Complex.exp_add]
      ring
    rw [hph, hsm, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, one_mul]
  rw [(locallyEquiv_iff_interactionCoeffs_eq _ _).mp hloc]
  let V : Matrix (Fin 4) (Fin 4) ℂ := sqiswMatrix * kronFin2 S₀ S₁ * sqiswMatrix
  have hV_su : V ∈ specialUnitaryGroup (Fin 4) ℂ := by
    have hK_su : kronFin2 S₀ S₁ ∈ specialUnitaryGroup (Fin 4) ℂ := by
      rw [mem_specialUnitaryGroup_iff]
      refine ⟨?_, ?_⟩
      · have hK : kronFin2 S₀ S₁ =
            (gate2EquivUnitaryFin4 (kroneckerGate S₀g S₁g) : Matrix (Fin 4) (Fin 4) ℂ) := by
          rw [gate2EquivUnitaryFin4_kroneckerGate, gate1EquivUnitaryFin2_gate1OfFin2,
            gate1EquivUnitaryFin2_gate1OfFin2]
        rw [hK]; exact (gate2EquivUnitaryFin4 _).2
      · rw [det_kronFin2, (mem_specialUnitaryGroup_iff.mp hS₀).2,
          (mem_specialUnitaryGroup_iff.mp hS₁).2]; norm_num
    exact mul_mem (mul_mem sqiswMatrix_mem_specialUnitaryGroup hK_su)
      sqiswMatrix_mem_specialUnitaryGroup
  obtain ⟨O, hO, hOS⟩ := exists_specialOrthogonal_of_specialUnitary_kron hS₀ hS₁
  obtain ⟨htr_re, _, he2_re⟩ := makhlin_two_sqisw_invariants hO hOS
  obtain ⟨k, ⟨hkW, A₀, A₁, C₀, C₁, hA₀, hA₁, hC₀, hC₁, g, hg, hV_kak⟩, _⟩ :=
    kak_decomposition hV_su
  have hk_eq : interactionCoeffs (sqisw * kroneckerGate S₀g S₁g * sqisw) = k := by
    rw [interactionCoeffs_eq_iff hkW, locallyEquiv_iff]
    have hg_u : g * star g = 1 := by rcases hg with rfl | rfl <;> simp
    have hgA₀ : g • A₀ ∈ unitaryGroup (Fin 2) ℂ := by
      rw [mem_unitaryGroup_iff, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hg_u,
        one_smul, mem_unitaryGroup_iff.mp (specialUnitaryGroup_le_unitaryGroup hA₀)]
    refine ⟨gate1OfFin2 (g • A₀) hgA₀, gate1OfFin2 A₁ (specialUnitaryGroup_le_unitaryGroup hA₁),
      gate1OfFin2 C₀ (specialUnitaryGroup_le_unitaryGroup hC₀),
      gate1OfFin2 C₁ (specialUnitaryGroup_le_unitaryGroup hC₁), ?_⟩
    apply gate2EquivUnitaryFin4.injective
    apply Subtype.ext
    rw [map_mul, map_mul, map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul,
      Submonoid.coe_mul, Submonoid.coe_mul, gate2EquivUnitaryFin4_sqisw,
      gate2EquivUnitaryFin4_kroneckerGate, gate2EquivUnitaryFin4_kroneckerGate,
      gate2EquivUnitaryFin4_kroneckerGate, gate2EquivUnitaryFin4_canonicalGate,
      gate1EquivUnitaryFin2_gate1OfFin2, gate1EquivUnitaryFin2_gate1OfFin2,
      gate1EquivUnitaryFin2_gate1OfFin2, gate1EquivUnitaryFin2_gate1OfFin2,
      gate1EquivUnitaryFin2_gate1OfFin2, gate1EquivUnitaryFin2_gate1OfFin2]
    have hsm : kronFin2 (g • A₀) A₁ = g • kronFin2 A₀ A₁ := by
      ext i j; simp [kronFin2_apply]; ring
    rw [hsm, Matrix.smul_mul, Matrix.smul_mul]
    exact hV_kak
  rw [hk_eq, mem_weylChamberTwoSQiSW_iff]
  refine ⟨hkW, ?_⟩
  rcases k with ⟨x, y, z⟩
  rcases (mem_weylChamber_iff _).mp hkW with ⟨hx, hyx, hzy, _⟩
  have htr_inv := trace_invariants_of_kak hA₀ hA₁ hC₀ hC₁ hg hV_kak
  obtain ⟨OB, hOB, hM_kak⟩ := makhlinMatrix_kak_form hA₀ hA₁ hC₀ hC₁ g (x, y, z)
  rw [← hV_kak] at hM_kak
  have htr_kak : (makhlinMatrix V).trace =
      g ^ 2 * (magicDiag (x, y, z) * magicDiag (x, y, z)).trace := by
    rw [hM_kak, Matrix.trace_smul]
    have hOBt : (OB.map ((↑) : ℝ → ℂ)) * (OB.map ((↑) : ℝ → ℂ))ᵀ = 1 := by
      have h1 := (mem_orthogonalGroup_iff (Fin 4) ℝ).mp hOB.1
      have h2 := congrArg (Matrix.map · ((↑) : ℝ → ℂ)) h1
      rw [ofReal_map_mul_tq, ofReal_map_one_tq] at h2
      exact h2
    rw [Matrix.trace_mul_cycle, hOBt, one_mul]; rfl
  have hcos_nonneg : 0 ≤ Real.cos (2 * x) * Real.cos (2 * y) * Real.cos (2 * z) := by
    have hcx : 0 ≤ Real.cos (2 * x) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg z], by linarith⟩
    have hcy : 0 ≤ Real.cos (2 * y) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg z], by linarith⟩
    have hcz : 0 ≤ Real.cos (2 * z) := by
      rcases abs_le.mp hzy with ⟨hz1, hz2⟩
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    positivity
  have hre_match : 4 * Real.cos (2 * x) * Real.cos (2 * y) * Real.cos (2 * z) =
      2 * (O 1 2 ^ 2 + O 2 1 ^ 2) := by
    rw [trace_magicDiag_sq] at htr_kak
    rcases hg with rfl | rfl
    · have h1 := congrArg Complex.re htr_kak
      simp only [one_pow, one_mul, add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im,
        one_mul, sub_zero, add_zero] at h1
      linarith
    · have h1 := congrArg Complex.re htr_kak
      simp only [I_sq, neg_one_mul, neg_re, add_re, ofReal_re, mul_re, I_re, zero_mul, I_im,
        ofReal_im, one_mul, sub_zero, add_zero] at h1
      have hsq_nn : 0 ≤ 2 * (O 1 2 ^ 2 + O 2 1 ^ 2) := by positivity
      linarith
  have he2_match : 2 * (Real.cos (4 * x) + Real.cos (4 * y) + Real.cos (4 * z)) =
      2 - 4 * (O 1 1 ^ 2 + O 2 2 ^ 2) + 4 * (O 1 1 * O 2 2 - O 1 2 * O 2 1) ^ 2 := by
    have h1 := htr_inv.1
    have h2 : (((makhlinMatrix V).trace ^ 2 - ((makhlinMatrix V) ^ 2).trace) / 2).re =
        2 * (((makhlinMatrix V).trace ^ 2 - ((makhlinMatrix V) ^ 2).trace) / 4).re := by
      simp only [div_ofNat_re]; ring
    linarith
  have hO_OT : O * Oᵀ = 1 := (mem_orthogonalGroup_iff (Fin 4) ℝ).mp hO.1
  have hu_norm : O 1 0 ^ 2 + O 1 1 ^ 2 + O 1 2 ^ 2 + O 1 3 ^ 2 = 1 := by
    have h := congrFun (congrFun hO_OT 1) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.one_apply_eq] at h
    linarith
  have hv_norm : O 2 0 ^ 2 + O 2 1 ^ 2 + O 2 2 ^ 2 + O 2 3 ^ 2 = 1 := by
    have h := congrFun (congrFun hO_OT 2) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.one_apply_eq] at h
    linarith
  have huv_orth : O 1 0 * O 2 0 + O 1 1 * O 2 1 + O 1 2 * O 2 2 + O 1 3 * O 2 3 = 0 := by
    have h := congrFun (congrFun hO_OT 1) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.one_apply_ne (by decide : (1 : Fin 4) ≠ 2)] at h
    linarith
  have hsine_nonneg :
      0 ≤ 16 * Real.sin (x + y + z) * Real.sin (x + y - z) *
        Real.sin (x - y + z) * Real.sin (x - y - z) := by
    rw [← trig_obstruction_identity]
    have hsq : 2 + 2 * (Real.cos (4 * x) + Real.cos (4 * y) + Real.cos (4 * z)) -
        8 * Real.cos (2 * x) * Real.cos (2 * y) * Real.cos (2 * z) =
        4 * (O 1 0 * O 2 3 - O 1 3 * O 2 0) ^ 2 := by
      rw [he2_match]
      have hre2 : 8 * Real.cos (2 * x) * Real.cos (2 * y) * Real.cos (2 * z) =
          4 * (O 1 2 ^ 2 + O 2 1 ^ 2) := by linarith
      rw [hre2]
      have hlag : 4 - 4 * (O 1 1 ^ 2 + O 1 2 ^ 2 + O 2 1 ^ 2 + O 2 2 ^ 2) +
          4 * (O 1 1 * O 2 2 - O 1 2 * O 2 1) ^ 2 =
          4 * ((1 - O 1 1 ^ 2 - O 1 2 ^ 2) * (1 - O 2 1 ^ 2 - O 2 2 ^ 2) -
            (O 1 1 * O 2 1 + O 1 2 * O 2 2) ^ 2) := by ring
      have hsub1 : 1 - O 1 1 ^ 2 - O 1 2 ^ 2 = O 1 0 ^ 2 + O 1 3 ^ 2 := by linarith
      have hsub2 : 1 - O 2 1 ^ 2 - O 2 2 ^ 2 = O 2 0 ^ 2 + O 2 3 ^ 2 := by linarith
      have hsub3 : O 1 1 * O 2 1 + O 1 2 * O 2 2 = -(O 1 0 * O 2 0 + O 1 3 * O 2 3) := by linarith
      linarith [hlag, show 4 * ((1 - O 1 1 ^ 2 - O 1 2 ^ 2) * (1 - O 2 1 ^ 2 - O 2 2 ^ 2) -
          (O 1 1 * O 2 1 + O 1 2 * O 2 2) ^ 2) = 4 * (O 1 0 * O 2 3 - O 1 3 * O 2 0) ^ 2 by
        rw [hsub1, hsub2, hsub3]; ring]
    rw [hsq]; positivity
  by_contra hlt_not
  have hlt : x < y + |z| := not_le.mp hlt_not
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs_z_pos : 0 < |z| := by linarith
  have heven : 16 * Real.sin (x + y + z) * Real.sin (x + y - z) *
      Real.sin (x - y + z) * Real.sin (x - y - z) =
      16 * Real.sin (x + y + |z|) * Real.sin (x + y - |z|) *
        Real.sin (x - y + |z|) * Real.sin (x - y - |z|) := by
    rcases le_or_gt 0 z with hz | hz
    · rw [abs_of_nonneg hz]
    · rw [abs_of_neg hz]; ring_nf
  rw [heven] at hsine_nonneg
  have hs1 : 0 < Real.sin (x + y + |z|) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs2 : 0 < Real.sin (x + y - |z|) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs3 : 0 < Real.sin (x - y + |z|) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs4 : Real.sin (x - y - |z|) < 0 := by
    have h := Real.sin_pos_of_pos_of_lt_pi (x := -(x - y - |z|)) (by linarith) (by linarith)
    rw [Real.sin_neg] at h; linarith
  have hpos : 0 < 16 * Real.sin (x + y + |z|) * Real.sin (x + y - |z|) *
      Real.sin (x - y + |z|) := by positivity
  nlinarith only [hsine_nonneg, hpos, hs4]

/-! ### Explicit `SO(4)` extension from orthonormal rows 1 and 2 via quaternions -/

/-- Any two orthonormal vectors `u, v ∈ ℝ⁴` extend to rows 1 and 2 of an element `O ∈ SO(4)`. -/
theorem exists_so4_rows12 (u v : Fin 4 → ℝ)
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 1)
    (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 1)
    (huv : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 = 0) :
    ∃ O : Matrix (Fin 4) (Fin 4) ℝ, O ∈ specialOrthogonalGroup (Fin 4) ℝ ∧
      (∀ j, O 1 j = u j) ∧ (∀ j, O 2 j = v j) := by
  let p₁ : ℝ := u 0 * v 1 - u 1 * v 0 - u 2 * v 3 + u 3 * v 2
  let p₂ : ℝ := u 0 * v 2 + u 1 * v 3 - u 2 * v 0 - u 3 * v 1
  let p₃ : ℝ := u 0 * v 3 - u 1 * v 2 + u 2 * v 1 - u 3 * v 0
  have hp_norm : p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 = 1 := by
    dsimp only [p₁, p₂, p₃]
    have h4 : (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3) ^ 2 +
        (u 0 * v 1 - u 1 * v 0 - u 2 * v 3 + u 3 * v 2) ^ 2 +
        (u 0 * v 2 + u 1 * v 3 - u 2 * v 0 - u 3 * v 1) ^ 2 +
        (u 0 * v 3 - u 1 * v 2 + u 2 * v 1 - u 3 * v 0) ^ 2 =
        (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
      ring
    rw [huv, hu, hv] at h4
    linarith
  have exists_bc : ∃ b₁ b₂ b₃ : ℝ, b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 = 1 ∧
      p₁ * b₁ + p₂ * b₂ + p₃ * b₃ = 0 := by
    by_cases h23 : p₂ ^ 2 + p₃ ^ 2 = 0
    · have hp2 : p₂ = 0 := by nlinarith only [h23, sq_nonneg p₂, sq_nonneg p₃]
      have hp3 : p₃ = 0 := by nlinarith only [h23, sq_nonneg p₂, sq_nonneg p₃]
      exact ⟨0, 1, 0, by norm_num, by rw [hp2, hp3]; ring⟩
    · have hpos : 0 < p₂ ^ 2 + p₃ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h23)
      let s := Real.sqrt (p₂ ^ 2 + p₃ ^ 2)
      have hs_sq : s ^ 2 = p₂ ^ 2 + p₃ ^ 2 := Real.sq_sqrt (le_of_lt hpos)
      have hs_ne : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
      refine ⟨0, -p₃ / s, p₂ / s, ?_, by ring⟩
      field_simp [hs_ne]
      linarith
  obtain ⟨b₁, b₂, b₃, hb_norm, hpb_orth⟩ := exists_bc
  let c₁ : ℝ := p₂ * b₃ - p₃ * b₂
  let c₂ : ℝ := p₃ * b₁ - p₁ * b₃
  let c₃ : ℝ := p₁ * b₂ - p₂ * b₁
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![0, b₁, b₂, b₃], ![1, 0, 0, 0], ![0, p₁, p₂, p₃], ![0, c₁, c₂, c₃]]
  let L : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![u 0, u 1, u 2, u 3], ![-u 1, u 0, u 3, -u 2],
      ![-u 2, -u 3, u 0, u 1], ![-u 3, u 2, -u 1, u 0]]
  have hM00 : M 0 0 = 0 := rfl
  have hM01 : M 0 1 = b₁ := rfl
  have hM02 : M 0 2 = b₂ := rfl
  have hM03 : M 0 3 = b₃ := rfl
  have hM10 : M 1 0 = 1 := rfl
  have hM11 : M 1 1 = 0 := rfl
  have hM12 : M 1 2 = 0 := rfl
  have hM13 : M 1 3 = 0 := rfl
  have hM20 : M 2 0 = 0 := rfl
  have hM21 : M 2 1 = p₁ := rfl
  have hM22 : M 2 2 = p₂ := rfl
  have hM23 : M 2 3 = p₃ := rfl
  have hM30 : M 3 0 = 0 := rfl
  have hM31 : M 3 1 = c₁ := rfl
  have hM32 : M 3 2 = c₂ := rfl
  have hM33 : M 3 3 = c₃ := rfl
  have hL00 : L 0 0 = u 0 := rfl
  have hL01 : L 0 1 = u 1 := rfl
  have hL02 : L 0 2 = u 2 := rfl
  have hL03 : L 0 3 = u 3 := rfl
  have hL10 : L 1 0 = -u 1 := rfl
  have hL11 : L 1 1 = u 0 := rfl
  have hL12 : L 1 2 = u 3 := rfl
  have hL13 : L 1 3 = -u 2 := rfl
  have hL20 : L 2 0 = -u 2 := rfl
  have hL21 : L 2 1 = -u 3 := rfl
  have hL22 : L 2 2 = u 0 := rfl
  have hL23 : L 2 3 = u 1 := rfl
  have hL30 : L 3 0 = -u 3 := rfl
  have hL31 : L 3 1 = u 2 := rfl
  have hL32 : L 3 2 = -u 1 := rfl
  have hL33 : L 3 3 = u 0 := rfl
  have hfin : ∀ {P : Fin 4 → Prop}, P 0 → P 1 → P 2 → P 3 → ∀ i, P i := by
    intro P h0 h1 h2 h3 i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hM_so : M ∈ specialOrthogonalGroup (Fin 4) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    refine ⟨(mem_orthogonalGroup_iff (Fin 4) ℝ).mpr ?_, ?_⟩
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      simp only [Matrix.transpose_apply]
      revert i j
      refine hfin ?_ ?_ ?_ ?_ <;> refine hfin ?_ ?_ ?_ ?_
      · rw [Matrix.one_apply_eq, hM00, hM01, hM02, hM03]; linear_combination hb_norm
      · rw [Matrix.one_apply_ne (by decide), hM00, hM01, hM02, hM03, hM10, hM11, hM12, hM13]; ring
      · rw [Matrix.one_apply_ne (by decide), hM00, hM01, hM02, hM03, hM20, hM21, hM22, hM23]
        linear_combination hpb_orth
      · rw [Matrix.one_apply_ne (by decide), hM00, hM01, hM02, hM03, hM30, hM31, hM32, hM33]
        dsimp only [c₁, c₂, c₃]; ring
      · rw [Matrix.one_apply_ne (by decide), hM10, hM11, hM12, hM13, hM00, hM01, hM02, hM03]; ring
      · rw [Matrix.one_apply_eq, hM10, hM11, hM12, hM13]; ring
      · rw [Matrix.one_apply_ne (by decide), hM10, hM11, hM12, hM13, hM20, hM21, hM22, hM23]; ring
      · rw [Matrix.one_apply_ne (by decide), hM10, hM11, hM12, hM13, hM30, hM31, hM32, hM33]; ring
      · rw [Matrix.one_apply_ne (by decide), hM20, hM21, hM22, hM23, hM00, hM01, hM02, hM03]
        linear_combination hpb_orth
      · rw [Matrix.one_apply_ne (by decide), hM20, hM21, hM22, hM23, hM10, hM11, hM12, hM13]; ring
      · rw [Matrix.one_apply_eq, hM20, hM21, hM22, hM23]; linear_combination hp_norm
      · rw [Matrix.one_apply_ne (by decide), hM20, hM21, hM22, hM23, hM30, hM31, hM32, hM33]
        dsimp only [c₁, c₂, c₃]; ring
      · rw [Matrix.one_apply_ne (by decide), hM30, hM31, hM32, hM33, hM00, hM01, hM02, hM03]
        dsimp only [c₁, c₂, c₃]; ring
      · rw [Matrix.one_apply_ne (by decide), hM30, hM31, hM32, hM33, hM10, hM11, hM12, hM13]; ring
      · rw [Matrix.one_apply_ne (by decide), hM30, hM31, hM32, hM33, hM20, hM21, hM22, hM23]
        dsimp only [c₁, c₂, c₃]; ring
      · rw [Matrix.one_apply_eq, hM30, hM31, hM32, hM33]
        dsimp only [c₁, c₂, c₃]
        have hlag : 0 * 0 + (p₂ * b₃ - p₃ * b₂) * (p₂ * b₃ - p₃ * b₂) +
            (p₃ * b₁ - p₁ * b₃) * (p₃ * b₁ - p₁ * b₃) +
            (p₁ * b₂ - p₂ * b₁) * (p₁ * b₂ - p₂ * b₁) =
            (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2) * (b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2) -
              (p₁ * b₁ + p₂ * b₂ + p₃ * b₃) ^ 2 := by ring
        rw [hlag, hp_norm, hb_norm, hpb_orth]; norm_num
    · rw [Matrix.det_fin_four, hM00, hM01, hM02, hM03, hM10, hM11, hM12, hM13,
        hM20, hM21, hM22, hM23, hM30, hM31, hM32, hM33]
      dsimp only [c₁, c₂, c₃]
      have hdet : 0 * (0 * (p₂ * (p₁ * b₂ - p₂ * b₁) - p₃ * (p₃ * b₁ - p₁ * b₃)) -
            0 * (p₁ * (p₁ * b₂ - p₂ * b₁) - p₃ * (p₂ * b₃ - p₃ * b₂)) +
            0 * (p₁ * (p₃ * b₁ - p₁ * b₃) - p₂ * (p₂ * b₃ - p₃ * b₂))) -
          b₁ * (1 * (p₂ * (p₁ * b₂ - p₂ * b₁) - p₃ * (p₃ * b₁ - p₁ * b₃)) -
            0 * (0 * (p₁ * b₂ - p₂ * b₁) - p₃ * 0) +
            0 * (0 * (p₃ * b₁ - p₁ * b₃) - p₂ * 0)) +
          b₂ * (1 * (p₁ * (p₁ * b₂ - p₂ * b₁) - p₃ * (p₂ * b₃ - p₃ * b₂)) -
            0 * (0 * (p₁ * b₂ - p₂ * b₁) - p₃ * 0) +
            0 * (0 * (p₂ * b₃ - p₃ * b₂) - p₁ * 0)) -
          b₃ * (1 * (p₁ * (p₃ * b₁ - p₁ * b₃) - p₂ * (p₂ * b₃ - p₃ * b₂)) -
            0 * (0 * (p₃ * b₁ - p₁ * b₃) - p₂ * 0) +
            0 * (0 * (p₂ * b₃ - p₃ * b₂) - p₁ * 0)) =
          (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2) * (b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2) -
            (p₁ * b₁ + p₂ * b₂ + p₃ * b₃) ^ 2 := by ring
      rw [hdet, hp_norm, hb_norm, hpb_orth]; norm_num
  have hL_so : L ∈ specialOrthogonalGroup (Fin 4) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    refine ⟨(mem_orthogonalGroup_iff (Fin 4) ℝ).mpr ?_, ?_⟩
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      simp only [Matrix.transpose_apply]
      revert i j
      refine hfin ?_ ?_ ?_ ?_ <;> refine hfin ?_ ?_ ?_ ?_
      · rw [Matrix.one_apply_eq, hL00, hL01, hL02, hL03]; linear_combination hu
      · rw [Matrix.one_apply_ne (by decide), hL00, hL01, hL02, hL03, hL10, hL11, hL12, hL13]; ring
      · rw [Matrix.one_apply_ne (by decide), hL00, hL01, hL02, hL03, hL20, hL21, hL22, hL23]; ring
      · rw [Matrix.one_apply_ne (by decide), hL00, hL01, hL02, hL03, hL30, hL31, hL32, hL33]; ring
      · rw [Matrix.one_apply_ne (by decide), hL10, hL11, hL12, hL13, hL00, hL01, hL02, hL03]; ring
      · rw [Matrix.one_apply_eq, hL10, hL11, hL12, hL13]; linear_combination hu
      · rw [Matrix.one_apply_ne (by decide), hL10, hL11, hL12, hL13, hL20, hL21, hL22, hL23]; ring
      · rw [Matrix.one_apply_ne (by decide), hL10, hL11, hL12, hL13, hL30, hL31, hL32, hL33]; ring
      · rw [Matrix.one_apply_ne (by decide), hL20, hL21, hL22, hL23, hL00, hL01, hL02, hL03]; ring
      · rw [Matrix.one_apply_ne (by decide), hL20, hL21, hL22, hL23, hL10, hL11, hL12, hL13]; ring
      · rw [Matrix.one_apply_eq, hL20, hL21, hL22, hL23]; linear_combination hu
      · rw [Matrix.one_apply_ne (by decide), hL20, hL21, hL22, hL23, hL30, hL31, hL32, hL33]; ring
      · rw [Matrix.one_apply_ne (by decide), hL30, hL31, hL32, hL33, hL00, hL01, hL02, hL03]; ring
      · rw [Matrix.one_apply_ne (by decide), hL30, hL31, hL32, hL33, hL10, hL11, hL12, hL13]; ring
      · rw [Matrix.one_apply_ne (by decide), hL30, hL31, hL32, hL33, hL20, hL21, hL22, hL23]; ring
      · rw [Matrix.one_apply_eq, hL30, hL31, hL32, hL33]; linear_combination hu
    · rw [Matrix.det_fin_four, hL00, hL01, hL02, hL03, hL10, hL11, hL12, hL13,
        hL20, hL21, hL22, hL23, hL30, hL31, hL32, hL33]
      have hdet : u 0 * (u 0 * (u 0 * u 0 - u 1 * -u 1) - u 3 * (-u 3 * u 0 - u 1 * u 2) +
            -u 2 * (-u 3 * -u 1 - u 0 * u 2)) -
          u 1 * (-u 1 * (u 0 * u 0 - u 1 * -u 1) - u 3 * (-u 2 * u 0 - u 1 * -u 3) +
            -u 2 * (-u 2 * -u 1 - u 0 * -u 3)) +
          u 2 * (-u 1 * (-u 3 * u 0 - u 1 * u 2) - u 0 * (-u 2 * u 0 - u 1 * -u 3) +
            -u 2 * (-u 2 * u 2 - -u 3 * -u 3)) -
          u 3 * (-u 1 * (-u 3 * -u 1 - u 0 * u 2) - u 0 * (-u 2 * -u 1 - u 0 * -u 3) +
            u 3 * (-u 2 * u 2 - -u 3 * -u 3)) =
          (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) ^ 2 := by ring
      rw [hdet, hu]; norm_num
  refine ⟨M * L, mul_mem hM_so hL_so, ?_, ?_⟩
  · refine hfin ?_ ?_ ?_ ?_
    · rw [Matrix.mul_apply, Fin.sum_univ_four, hM10, hM11, hM12, hM13, hL00]; ring
    · rw [Matrix.mul_apply, Fin.sum_univ_four, hM10, hM11, hM12, hM13, hL01]; ring
    · rw [Matrix.mul_apply, Fin.sum_univ_four, hM10, hM11, hM12, hM13, hL02]; ring
    · rw [Matrix.mul_apply, Fin.sum_univ_four, hM10, hM11, hM12, hM13, hL03]; ring
  · refine hfin ?_ ?_ ?_ ?_
    · rw [Matrix.mul_apply, Fin.sum_univ_four, hM20, hM21, hM22, hM23, hL00, hL10, hL20, hL30]
      dsimp only [p₁, p₂, p₃]; linear_combination v 0 * hu - u 0 * huv
    · rw [Matrix.mul_apply, Fin.sum_univ_four, hM20, hM21, hM22, hM23, hL01, hL11, hL21, hL31]
      dsimp only [p₁, p₂, p₃]; linear_combination v 1 * hu - u 1 * huv
    · rw [Matrix.mul_apply, Fin.sum_univ_four, hM20, hM21, hM22, hM23, hL02, hL12, hL22, hL32]
      dsimp only [p₁, p₂, p₃]; linear_combination v 2 * hu - u 2 * huv
    · rw [Matrix.mul_apply, Fin.sum_univ_four, hM20, hM21, hM22, hM23, hL03, hL13, hL23, hL33]
      dsimp only [p₁, p₂, p₃]; linear_combination v 3 * hu - u 3 * huv

/-! ### Unit-quartic power-sum uniqueness (avoids `tr(M⁴)` expansion) -/

/-- Two 4-tuples of unit complex numbers of product `1` sharing their sum `e₁` and `Re(e₂)` have
identical power sums `∑ wⱼᵐ` for every `m : ℕ`. -/
theorem power_sums_eq_of_unit_prod_one (w₁ w₂ : Fin 4 → ℂ)
    (hn₁ : ∀ j, w₁ j * star (w₁ j) = 1) (hn₂ : ∀ j, w₂ j * star (w₂ j) = 1)
    (hp₁ : w₁ 0 * w₁ 1 * w₁ 2 * w₁ 3 = 1) (hp₂ : w₂ 0 * w₂ 1 * w₂ 2 * w₂ 3 = 1)
    (he₁ : w₁ 0 + w₁ 1 + w₁ 2 + w₁ 3 = w₂ 0 + w₂ 1 + w₂ 2 + w₂ 3)
    (he₂_re : (w₁ 0 * w₁ 1 + w₁ 0 * w₁ 2 + w₁ 0 * w₁ 3 +
        w₁ 1 * w₁ 2 + w₁ 1 * w₁ 3 + w₁ 2 * w₁ 3).re =
      (w₂ 0 * w₂ 1 + w₂ 0 * w₂ 2 + w₂ 0 * w₂ 3 +
        w₂ 1 * w₂ 2 + w₂ 1 * w₂ 3 + w₂ 2 * w₂ 3).re) :
    ∀ m : ℕ, ∑ j : Fin 4, w₁ j ^ m = ∑ j : Fin 4, w₂ j ^ m := by
  have e2_im_zero (w : Fin 4 → ℂ) (hn : ∀ j, w j * star (w j) = 1)
      (hp : w 0 * w 1 * w 2 * w 3 = 1) :
      (w 0 * w 1 + w 0 * w 2 + w 0 * w 3 + w 1 * w 2 + w 1 * w 3 + w 2 * w 3).im = 0 := by
    have hpair (a b c d : ℂ) (ha : a * star a = 1) (hb : b * star b = 1)
        (hprod : a * b * c * d = 1) : star (a * b) = c * d := by
      have hne : a * b ≠ 0 := fun h0 => by
        have : (a * b) * (c * d) = 1 := by linear_combination hprod
        simp [h0] at this
      apply mul_left_cancel₀ hne
      calc
        a * b * star (a * b) = (a * star a) * (b * star b) := by rw [star_mul']; ring
        _ = 1 := by rw [ha, hb, mul_one]
        _ = a * b * (c * d) := by linear_combination -hprod
    have h01 := hpair (w 0) (w 1) (w 2) (w 3) (hn 0) (hn 1) hp
    have h02 := hpair (w 0) (w 2) (w 1) (w 3) (hn 0) (hn 2) (by linear_combination hp)
    have h03 := hpair (w 0) (w 3) (w 1) (w 2) (hn 0) (hn 3) (by linear_combination hp)
    have h12 : star (w 1 * w 2) = w 0 * w 3 := by rw [← h03, star_star]
    have h13 : star (w 1 * w 3) = w 0 * w 2 := by rw [← h02, star_star]
    have h23 : star (w 2 * w 3) = w 0 * w 1 := by rw [← h01, star_star]
    have hst : star (w 0 * w 1 + w 0 * w 2 + w 0 * w 3 + w 1 * w 2 + w 1 * w 3 + w 2 * w 3) =
        w 0 * w 1 + w 0 * w 2 + w 0 * w 3 + w 1 * w 2 + w 1 * w 3 + w 2 * w 3 := by
      simp only [star_add, h01, h02, h03, h12, h13, h23]; ring
    have him := congrArg Complex.im hst
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  have e3_eq_star_e1 (w : Fin 4 → ℂ) (hn : ∀ j, w j * star (w j) = 1)
      (hp : w 0 * w 1 * w 2 * w 3 = 1) :
      w 0 * w 1 * w 2 + w 0 * w 1 * w 3 + w 0 * w 2 * w 3 + w 1 * w 2 * w 3 =
        star (w 0 + w 1 + w 2 + w 3) := by
    have ht (a b c d : ℂ) (hd : d * star d = 1) (hprod : a * b * c * d = 1) :
        a * b * c = star d := by
      have hne : d ≠ 0 := fun h0 => by simp [h0] at hd
      apply mul_right_cancel₀ hne
      calc
        a * b * c * d = 1 := hprod
        _ = d * star d := hd.symm
        _ = star d * d := mul_comm _ _
    have h3 := ht (w 0) (w 1) (w 2) (w 3) (hn 3) hp
    have h2 := ht (w 0) (w 1) (w 3) (w 2) (hn 2) (by linear_combination hp)
    have h1 := ht (w 0) (w 2) (w 3) (w 1) (hn 1) (by linear_combination hp)
    have h0 := ht (w 1) (w 2) (w 3) (w 0) (hn 0) (by linear_combination hp)
    simp only [star_add, h0, h1, h2, h3]; ring
  have he₂ : w₁ 0 * w₁ 1 + w₁ 0 * w₁ 2 + w₁ 0 * w₁ 3 +
      w₁ 1 * w₁ 2 + w₁ 1 * w₁ 3 + w₁ 2 * w₁ 3 =
      w₂ 0 * w₂ 1 + w₂ 0 * w₂ 2 + w₂ 0 * w₂ 3 +
      w₂ 1 * w₂ 2 + w₂ 1 * w₂ 3 + w₂ 2 * w₂ 3 :=
    Complex.ext he₂_re ((e2_im_zero w₁ hn₁ hp₁).trans (e2_im_zero w₂ hn₂ hp₂).symm)
  have he₃ : w₁ 0 * w₁ 1 * w₁ 2 + w₁ 0 * w₁ 1 * w₁ 3 +
      w₁ 0 * w₁ 2 * w₁ 3 + w₁ 1 * w₁ 2 * w₁ 3 =
      w₂ 0 * w₂ 1 * w₂ 2 + w₂ 0 * w₂ 1 * w₂ 3 +
      w₂ 0 * w₂ 2 * w₂ 3 + w₂ 1 * w₂ 2 * w₂ 3 := by
    rw [e3_eq_star_e1 w₁ hn₁ hp₁, e3_eq_star_e1 w₂ hn₂ hp₂, he₁]
  have hpoly : (Polynomial.X - Polynomial.C (w₁ 0)) * (Polynomial.X - Polynomial.C (w₁ 1)) *
      (Polynomial.X - Polynomial.C (w₁ 2)) * (Polynomial.X - Polynomial.C (w₁ 3)) =
      (Polynomial.X - Polynomial.C (w₂ 0)) * (Polynomial.X - Polynomial.C (w₂ 1)) *
      (Polynomial.X - Polynomial.C (w₂ 2)) * (Polynomial.X - Polynomial.C (w₂ 3)) := by
    have hexp (w : Fin 4 → ℂ) :
        (Polynomial.X - Polynomial.C (w 0)) * (Polynomial.X - Polynomial.C (w 1)) *
          (Polynomial.X - Polynomial.C (w 2)) * (Polynomial.X - Polynomial.C (w 3)) =
        Polynomial.X ^ 4 - Polynomial.C (w 0 + w 1 + w 2 + w 3) * Polynomial.X ^ 3 +
          Polynomial.C (w 0 * w 1 + w 0 * w 2 + w 0 * w 3 +
            w 1 * w 2 + w 1 * w 3 + w 2 * w 3) * Polynomial.X ^ 2 -
          Polynomial.C (w 0 * w 1 * w 2 + w 0 * w 1 * w 3 +
            w 0 * w 2 * w 3 + w 1 * w 2 * w 3) * Polynomial.X +
          Polynomial.C (w 0 * w 1 * w 2 * w 3) := by
      simp only [map_add, map_mul]; ring
    rw [hexp w₁, hexp w₂, he₁, he₂, he₃, hp₁, hp₂]
  have hroots : ({w₁ 0, w₁ 1, w₁ 2, w₁ 3} : Multiset ℂ) = {w₂ 0, w₂ 1, w₂ 2, w₂ 3} := by
    have hrl (w : Fin 4 → ℂ) :
        ((Polynomial.X - Polynomial.C (w 0)) * (Polynomial.X - Polynomial.C (w 1)) *
          (Polynomial.X - Polynomial.C (w 2)) * (Polynomial.X - Polynomial.C (w 3))).roots =
        ({w 0, w 1, w 2, w 3} : Multiset ℂ) := by
      have hne (c : ℂ) : (Polynomial.X - Polynomial.C c : Polynomial ℂ) ≠ 0 :=
        Polynomial.X_sub_C_ne_zero c
      rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (hne _) (hne _)) (hne _))
          (hne _)),
        Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (hne _) (hne _)) (hne _)),
        Polynomial.roots_mul (mul_ne_zero (hne _) (hne _))]
      simp only [Polynomial.roots_X_sub_C]
      rw [show ({w 0} + {w 1} + {w 2} + {w 3} : Multiset ℂ) = {w 0, w 1, w 2, w 3} by rfl]
    rw [← hrl w₁, ← hrl w₂, hpoly]
  intro m
  have hmap := congrArg (fun s : Multiset ℂ => (s.map (fun z => z ^ m)).sum) hroots
  simpa [Fin.sum_univ_four, add_assoc] using hmap

end Papers.arxiv_2412_14828
