module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antonio J. Calderón Martín and José M. Sánchez Delgado, "On the Structure of Graded Lie
Superalgebras", arXiv:2403.08494 (v1, 2024-03-13; DOI 10.1142/S0217732312501428),
https://arxiv.org/abs/2403.08494. Original paper copyright (c) 2012/2024 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2403.08494/README.md. -/

public import Papers.arxiv_2403_08494.Counterexample
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Orthosymplectic `osp(1|2)` Model and Joint Non-Vacuity Witness for `\label{teo4}`

This module constructs two explicit finite-dimensional group-graded Lie superalgebras over `ℚ`,
building on `Papers/arxiv-2403.08494/Counterexample.lean`:

1. The `5`-dimensional orthosymplectic Lie superalgebra `osp(1|2)` over `ℚ` (`OspModel`), graded by
   `Multiplicative (ZMod 7)` with `4`-element connected `G`-support, proved gr-simple of maximal
   length and `Σ_G`-multiplicative.
2. The `8`-dimensional product `OspModel × SmallModel` on `(Fin 5 ⊕ Fin 3) → ℚ`, graded by
   `Multiplicative (ZMod 7 × ZMod 2)`, serving as a joint non-vacuity witness for the global
   decomposition theorem `exists_grSimple_and_smallSupport_decomposition` (`\label{teo4}`) in which
   both the gr-simple index type `K_idx` and the non-gr-simple small-support index type `Q_idx` are
   simultaneously nonempty.

## Main declarations

- `Papers.arxiv_2403_08494.ospModelParity`,
  `Papers.arxiv_2403_08494.ospModelGrading`,
  `Papers.arxiv_2403_08494.ospModelLieSuperalgebra`,
  `Papers.arxiv_2403_08494.isGrSimple_ospModel`: the `5`-dimensional gr-simple `osp(1|2)`
  model.
- `Papers.arxiv_2403_08494.jointWitnessParity`,
  `Papers.arxiv_2403_08494.jointWitnessGrading`,
  `Papers.arxiv_2403_08494.nonvacuity_teo4_both_summands_nonempty`: `8`-dimensional joint
  witness for `\label{teo4}` inhabiting both `K_idx` and `Q_idx`.

## Source correspondence

- `main.tex` (`arXiv:2403.08494v1`), Section 3: `\label{lema4I}`
  (`OspModel` gr-simplicity witness) and `\label{teo4}` (joint intended-domain non-vacuity witness).
-/

@[expose] public section

namespace Papers.arxiv_2403_08494

open Superalgebra

/-! ### 1. The `5`-dimensional gr-simple `osp(1|2)` model (`OspModel`) on `Fin 5 → ℚ` -/

section OspModel

/-- Standard basis vector `e_a` in `Fin 5 → ℚ`. -/
private abbrev e5 (a : Fin 5) : Fin 5 → ℚ := Pi.single a (1 : ℚ)

/-- Parity assignment `![0, 0, 0, 1, 1]` on `Fin 5` (`H, E, F` even; `X, Y` odd). -/
def ospModelParityDeg : Fin 5 → ZMod 2 := ![0, 0, 0, 1, 1]

/-- `Multiplicative (ZMod 7)`-degree assignment `![0, 2, 5, 1, 6]` on `Fin 5`. -/
def ospModelGroupDeg : Fin 5 → Multiplicative (ZMod 7) :=
  ![Multiplicative.ofAdd 0, Multiplicative.ofAdd 2, Multiplicative.ofAdd 5,
    Multiplicative.ofAdd 1, Multiplicative.ofAdd 6]

/-- `ZMod 2`-grading on `Fin 5 → ℚ` for `OspModel`. -/
abbrev ospModelParity : ZMod 2 → Submodule ℚ (Fin 5 → ℚ) :=
  coordSubspace ℚ ospModelParityDeg

/-- `Multiplicative (ZMod 7)`-grading on `Fin 5 → ℚ` for `OspModel`. -/
abbrev ospModelGrading : Multiplicative (ZMod 7) → Submodule ℚ (Fin 5 → ℚ) :=
  coordSubspace ℚ ospModelGroupDeg

/-- Explicit `osp(1|2)` superbracket on `Fin 5 → ℚ`
(`0 = H`, `1 = E`, `2 = F`, `3 = X`, `4 = Y`). -/
def ospModelBracket : (Fin 5 → ℚ) →ₗ[ℚ] (Fin 5 → ℚ) →ₗ[ℚ] (Fin 5 → ℚ) :=
  LinearMap.mk₂ ℚ
    (fun x y ↦
      ![(x 1 * y 2 - x 2 * y 1) - (x 3 * y 4 + x 4 * y 3),
        2 * (x 0 * y 1 - x 1 * y 0) + 2 * (x 3 * y 3),
        -2 * (x 0 * y 2 - x 2 * y 0) - 2 * (x 4 * y 4),
        (x 0 * y 3 - x 3 * y 0) + (x 1 * y 4 - x 4 * y 1),
        -(x 0 * y 4 - x 4 * y 0) + (x 2 * y 3 - x 3 * y 2)])
    (fun x y z ↦ funext fun a ↦ by fin_cases a <;> dsimp <;> ring)
    (fun r x y ↦ funext fun a ↦ by fin_cases a <;> dsimp <;> ring)
    (fun x y z ↦ funext fun a ↦ by fin_cases a <;> dsimp <;> ring)
    (fun r x y ↦ funext fun a ↦ by fin_cases a <;> dsimp <;> ring)

@[simp]
theorem ospModelBracket_apply_zero (x y : Fin 5 → ℚ) :
    ospModelBracket x y 0 = (x 1 * y 2 - x 2 * y 1) - (x 3 * y 4 + x 4 * y 3) := rfl

@[simp]
theorem ospModelBracket_apply_one (x y : Fin 5 → ℚ) :
    ospModelBracket x y 1 = 2 * (x 0 * y 1 - x 1 * y 0) + 2 * (x 3 * y 3) := rfl

@[simp]
theorem ospModelBracket_apply_two (x y : Fin 5 → ℚ) :
    ospModelBracket x y 2 = -2 * (x 0 * y 2 - x 2 * y 0) - 2 * (x 4 * y 4) := rfl

@[simp]
theorem ospModelBracket_apply_three (x y : Fin 5 → ℚ) :
    ospModelBracket x y 3 = (x 0 * y 3 - x 3 * y 0) + (x 1 * y 4 - x 4 * y 1) := rfl

@[simp]
theorem ospModelBracket_apply_four (x y : Fin 5 → ℚ) :
    ospModelBracket x y 4 = -(x 0 * y 4 - x 4 * y 0) + (x 2 * y 3 - x 3 * y 2) := rfl

/-- Lie superalgebra instance on `OspModel` (`osp(1|2)` over `ℚ`). -/
instance ospModelLieSuperalgebra : LieSuperalgebra ℚ ospModelParity where
  bracket := ospModelBracket
  bracket_mem_grading := fun {i j x y} hx hy a ha ↦ by
    rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
    · have hx3 : x 3 = 0 := hx 3 (by decide)
      have hx4 : x 4 = 0 := hx 4 (by decide)
      have hy3 : y 3 = 0 := hy 3 (by decide)
      have hy4 : y 4 = 0 := hy 4 (by decide)
      fin_cases a
      · exfalso; exact ha (by decide)
      · exfalso; exact ha (by decide)
      · exfalso; exact ha (by decide)
      · simp [hx3, hx4, hy3, hy4]
      · simp [hx3, hx4, hy3, hy4]
    · have hx3 : x 3 = 0 := hx 3 (by decide)
      have hx4 : x 4 = 0 := hx 4 (by decide)
      have hy0 : y 0 = 0 := hy 0 (by decide)
      have hy1 : y 1 = 0 := hy 1 (by decide)
      have hy2 : y 2 = 0 := hy 2 (by decide)
      fin_cases a
      · simp [hx3, hx4, hy1, hy2]
      · simp [hx3, hy0, hy1]
      · simp [hx4, hy0, hy2]
      · exfalso; exact ha (by decide)
      · exfalso; exact ha (by decide)
    · have hx0 : x 0 = 0 := hx 0 (by decide)
      have hx1 : x 1 = 0 := hx 1 (by decide)
      have hx2 : x 2 = 0 := hx 2 (by decide)
      have hy3 : y 3 = 0 := hy 3 (by decide)
      have hy4 : y 4 = 0 := hy 4 (by decide)
      fin_cases a
      · simp [hx1, hx2, hy3, hy4]
      · simp [hx0, hx1, hy3]
      · simp [hx0, hx2, hy4]
      · exfalso; exact ha (by decide)
      · exfalso; exact ha (by decide)
    · have hx0 : x 0 = 0 := hx 0 (by decide)
      have hx1 : x 1 = 0 := hx 1 (by decide)
      have hx2 : x 2 = 0 := hx 2 (by decide)
      have hy0 : y 0 = 0 := hy 0 (by decide)
      have hy1 : y 1 = 0 := hy 1 (by decide)
      have hy2 : y 2 = 0 := hy 2 (by decide)
      fin_cases a
      · exfalso; exact ha (by decide)
      · exfalso; exact ha (by decide)
      · exfalso; exact ha (by decide)
      · simp [hx0, hx1, hy0, hy1]
      · simp [hx0, hx2, hy0, hy2]
  bracket_skew := fun {i j x y} hx hy ↦ funext fun a ↦ by
    rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
    · have hx3 : x 3 = 0 := hx 3 (by decide)
      have hx4 : x 4 = 0 := hx 4 (by decide)
      have hy3 : y 3 = 0 := hy 3 (by decide)
      have hy4 : y 4 = 0 := hy 4 (by decide)
      simp only [koszulSign_zero_left, one_smul]
      fin_cases a <;> simp [hx3, hx4, hy3, hy4] <;> ring
    · have hx3 : x 3 = 0 := hx 3 (by decide)
      have hx4 : x 4 = 0 := hx 4 (by decide)
      have hy0 : y 0 = 0 := hy 0 (by decide)
      have hy1 : y 1 = 0 := hy 1 (by decide)
      have hy2 : y 2 = 0 := hy 2 (by decide)
      simp only [koszulSign_zero_left, one_smul]
      fin_cases a <;> simp [hx3, hx4, hy0, hy1, hy2] <;> ring
    · have hx0 : x 0 = 0 := hx 0 (by decide)
      have hx1 : x 1 = 0 := hx 1 (by decide)
      have hx2 : x 2 = 0 := hx 2 (by decide)
      have hy3 : y 3 = 0 := hy 3 (by decide)
      have hy4 : y 4 = 0 := hy 4 (by decide)
      simp only [koszulSign_zero_right, one_smul]
      fin_cases a <;> simp [hx0, hx1, hx2, hy3, hy4] <;> ring
    · have hx0 : x 0 = 0 := hx 0 (by decide)
      have hx1 : x 1 = 0 := hx 1 (by decide)
      have hx2 : x 2 = 0 := hx 2 (by decide)
      have hy0 : y 0 = 0 := hy 0 (by decide)
      have hy1 : y 1 = 0 := hy 1 (by decide)
      have hy2 : y 2 = 0 := hy 2 (by decide)
      simp only [koszulSign_one_one, Units.neg_smul, one_smul, neg_neg]
      fin_cases a <;> simp [hx0, hx1, hx2, hy0, hy1, hy2] <;> ring
  bracket_jacobi := fun {i j x y} z hx hy ↦ funext fun a ↦ by
    rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
    · have hx3 : x 3 = 0 := hx 3 (by decide)
      have hx4 : x 4 = 0 := hx 4 (by decide)
      have hy3 : y 3 = 0 := hy 3 (by decide)
      have hy4 : y 4 = 0 := hy 4 (by decide)
      simp only [koszulSign_zero_left, one_smul]
      fin_cases a <;> simp [hx3, hx4, hy3, hy4] <;> ring
    · have hx3 : x 3 = 0 := hx 3 (by decide)
      have hx4 : x 4 = 0 := hx 4 (by decide)
      have hy0 : y 0 = 0 := hy 0 (by decide)
      have hy1 : y 1 = 0 := hy 1 (by decide)
      have hy2 : y 2 = 0 := hy 2 (by decide)
      simp only [koszulSign_zero_left, one_smul]
      fin_cases a <;> simp [hx3, hx4, hy0, hy1, hy2] <;> ring
    · have hx0 : x 0 = 0 := hx 0 (by decide)
      have hx1 : x 1 = 0 := hx 1 (by decide)
      have hx2 : x 2 = 0 := hx 2 (by decide)
      have hy3 : y 3 = 0 := hy 3 (by decide)
      have hy4 : y 4 = 0 := hy 4 (by decide)
      simp only [koszulSign_zero_right, one_smul]
      fin_cases a <;> simp [hx0, hx1, hx2, hy3, hy4] <;> ring
    · have hx0 : x 0 = 0 := hx 0 (by decide)
      have hx1 : x 1 = 0 := hx 1 (by decide)
      have hx2 : x 2 = 0 := hx 2 (by decide)
      have hy0 : y 0 = 0 := hy 0 (by decide)
      have hy1 : y 1 = 0 := hy 1 (by decide)
      have hy2 : y 2 = 0 := hy 2 (by decide)
      simp only [koszulSign_one_one, Units.neg_smul, one_smul]
      fin_cases a <;> simp [hx0, hx1, hx2, hy0, hy1, hy2] <;> ring

/-- `OspModel` is a compatible `Multiplicative (ZMod 7)`-graded Lie superalgebra. -/
instance instIsGroupGradedOspModel :
    IsGroupGraded ospModelParity ospModelGrading where
  graded_piece := isGradedSubmodule_coordSubspace ospModelParityDeg ospModelGroupDeg
  bracket_mem := fun {g g' x y} hx hy a ha ↦ by
    change ospModelBracket x y a = 0
    have hx_sum : x = x 0 • e5 0 + x 1 • e5 1 + x 2 • e5 2 + x 3 • e5 3 + x 4 • e5 4 := by
      ext b; fin_cases b <;> simp [e5]
    have hy_sum : y = y 0 • e5 0 + y 1 • e5 1 + y 2 • e5 2 + y 3 • e5 3 + y 4 • e5 4 := by
      ext b; fin_cases b <;> simp [e5]
    have hcell : ∀ i j : Fin 5,
        (x i * y j) * ospModelBracket (e5 i) (e5 j) a = 0 := fun i j ↦ by
      by_cases hxi : x i = 0
      · simp [hxi]
      · by_cases hyj : y j = 0
        · simp [hyj]
        · have hgi : ospModelGroupDeg i = g := by
            by_contra hne; exact hxi (hx i hne)
          have hgj : ospModelGroupDeg j = g' := by
            by_contra hne; exact hyj (hy j hne)
          have ha_ne : ospModelGroupDeg a ≠ ospModelGroupDeg i * ospModelGroupDeg j := by
            rwa [hgi, hgj]
          suffices ospModelBracket (e5 i) (e5 j) a = 0 by simp [this]
          fin_cases i <;> fin_cases j <;> fin_cases a <;>
            first | (exfalso; exact ha_ne (by decide)) | simp [e5]
    rw [hx_sum, hy_sum]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hbil : ∀ (i : Fin 5),
        x i * (y 0 * ospModelBracket (e5 i) (e5 0) a +
          y 1 * ospModelBracket (e5 i) (e5 1) a +
          y 2 * ospModelBracket (e5 i) (e5 2) a +
          y 3 * ospModelBracket (e5 i) (e5 3) a +
          y 4 * ospModelBracket (e5 i) (e5 4) a) = 0 := fun i ↦ by
      have c0 := hcell i 0
      have c1 := hcell i 1
      have c2 := hcell i 2
      have c3 := hcell i 3
      have c4 := hcell i 4
      linarith
    have b0 := hbil 0
    have b1 := hbil 1
    have b2 := hbil 2
    have b3 := hbil 3
    have b4 := hbil 4
    linarith

/-- Explicit `G`-support `{ofAdd 1, ofAdd 2, ofAdd 5, ofAdd 6}` of `OspModel`. -/
theorem support_ospModelGrading :
    support ospModelGrading =
      {Multiplicative.ofAdd 1, Multiplicative.ofAdd 2,
        Multiplicative.ofAdd 5, Multiplicative.ofAdd 6} := by
  ext g
  rw [mem_support_iff]
  have hg_eq : g = Multiplicative.ofAdd g.toAdd := rfl
  rw [hg_eq]
  generalize g.toAdd = z
  fin_cases z
  · exact ⟨fun ⟨hne, _⟩ ↦ absurd rfl hne,
      fun h ↦ by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h; revert h; decide⟩
  · exact ⟨fun _ ↦ Or.inl rfl,
      fun _ ↦ ⟨by decide, coordSubspace_ne_bot_of_eq (K := ℚ) (3 : Fin 5) rfl⟩⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inl rfl),
      fun _ ↦ ⟨by decide, coordSubspace_ne_bot_of_eq (K := ℚ) (1 : Fin 5) rfl⟩⟩
  · have hb : ospModelGrading (Multiplicative.ofAdd 3) = ⊥ :=
      coordSubspace_eq_bot_of_forall_ne fun a ↦ by fin_cases a <;> decide
    exact ⟨fun ⟨_, hne⟩ ↦ absurd hb hne,
      fun h ↦ by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h; revert h; decide⟩
  · have hb : ospModelGrading (Multiplicative.ofAdd 4) = ⊥ :=
      coordSubspace_eq_bot_of_forall_ne fun a ↦ by fin_cases a <;> decide
    exact ⟨fun ⟨_, hne⟩ ↦ absurd hb hne,
      fun h ↦ by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h; revert h; decide⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inl rfl)),
      fun _ ↦ ⟨by decide, coordSubspace_ne_bot_of_eq (K := ℚ) (2 : Fin 5) rfl⟩⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inr rfl)),
      fun _ ↦ ⟨by decide, coordSubspace_ne_bot_of_eq (K := ℚ) (4 : Fin 5) rfl⟩⟩

/-- Explicit parity-`0` support `{ofAdd 2, ofAdd 5}` of `OspModel`. -/
private lemma paritySupport_zero_ospModel :
    paritySupport ospModelParity ospModelGrading 0 =
      {Multiplicative.ofAdd 2, Multiplicative.ofAdd 5} := by
  ext g
  rw [mem_paritySupport_iff, coordSubspace_inf_eq]
  have hg_eq : g = Multiplicative.ofAdd g.toAdd := rfl
  rw [hg_eq]
  generalize g.toAdd = z
  fin_cases z
  · exact ⟨fun ⟨hne, _⟩ ↦ absurd rfl hne,
      fun h ↦ by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h; revert h; decide⟩
  · have hb : coordSubspace ℚ (fun a ↦ (ospModelGroupDeg a, ospModelParityDeg a))
        (Multiplicative.ofAdd 1, 0) = ⊥ :=
      coordSubspace_eq_bot_of_forall_ne fun a ↦ by fin_cases a <;> decide
    exact ⟨fun ⟨_, hne⟩ ↦ absurd hb hne,
      fun h ↦ by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h; revert h; decide⟩
  · exact ⟨fun _ ↦ Or.inl rfl,
      fun _ ↦ ⟨by decide, coordSubspace_ne_bot_of_eq (K := ℚ) (1 : Fin 5) rfl⟩⟩
  · have hb : coordSubspace ℚ (fun a ↦ (ospModelGroupDeg a, ospModelParityDeg a))
        (Multiplicative.ofAdd 3, 0) = ⊥ :=
      coordSubspace_eq_bot_of_forall_ne fun a ↦ by fin_cases a <;> decide
    exact ⟨fun ⟨_, hne⟩ ↦ absurd hb hne,
      fun h ↦ by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h; revert h; decide⟩
  · have hb : coordSubspace ℚ (fun a ↦ (ospModelGroupDeg a, ospModelParityDeg a))
        (Multiplicative.ofAdd 4, 0) = ⊥ :=
      coordSubspace_eq_bot_of_forall_ne fun a ↦ by fin_cases a <;> decide
    exact ⟨fun ⟨_, hne⟩ ↦ absurd hb hne,
      fun h ↦ by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h; revert h; decide⟩
  · exact ⟨fun _ ↦ Or.inr rfl,
      fun _ ↦ ⟨by decide, coordSubspace_ne_bot_of_eq (K := ℚ) (2 : Fin 5) rfl⟩⟩
  · have hb : coordSubspace ℚ (fun a ↦ (ospModelGroupDeg a, ospModelParityDeg a))
        (Multiplicative.ofAdd 6, 0) = ⊥ :=
      coordSubspace_eq_bot_of_forall_ne fun a ↦ by fin_cases a <;> decide
    exact ⟨fun ⟨_, hne⟩ ↦ absurd hb hne,
      fun h ↦ by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h; revert h; decide⟩

/-- Explicit parity-`1` support `{ofAdd 1, ofAdd 6}` of `OspModel`. -/
private lemma paritySupport_one_ospModel :
    paritySupport ospModelParity ospModelGrading 1 =
      {Multiplicative.ofAdd 1, Multiplicative.ofAdd 6} := by
  ext g
  rw [mem_paritySupport_iff, coordSubspace_inf_eq]
  have hg_eq : g = Multiplicative.ofAdd g.toAdd := rfl
  rw [hg_eq]
  generalize g.toAdd = z
  fin_cases z
  · exact ⟨fun ⟨hne, _⟩ ↦ absurd rfl hne,
      fun h ↦ by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h; revert h; decide⟩
  · exact ⟨fun _ ↦ Or.inl rfl,
      fun _ ↦ ⟨by decide, coordSubspace_ne_bot_of_eq (K := ℚ) (3 : Fin 5) rfl⟩⟩
  · have hb : coordSubspace ℚ (fun a ↦ (ospModelGroupDeg a, ospModelParityDeg a))
        (Multiplicative.ofAdd 2, 1) = ⊥ :=
      coordSubspace_eq_bot_of_forall_ne fun a ↦ by fin_cases a <;> decide
    exact ⟨fun ⟨_, hne⟩ ↦ absurd hb hne,
      fun h ↦ by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h; revert h; decide⟩
  · have hb : coordSubspace ℚ (fun a ↦ (ospModelGroupDeg a, ospModelParityDeg a))
        (Multiplicative.ofAdd 3, 1) = ⊥ :=
      coordSubspace_eq_bot_of_forall_ne fun a ↦ by fin_cases a <;> decide
    exact ⟨fun ⟨_, hne⟩ ↦ absurd hb hne,
      fun h ↦ by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h; revert h; decide⟩
  · have hb : coordSubspace ℚ (fun a ↦ (ospModelGroupDeg a, ospModelParityDeg a))
        (Multiplicative.ofAdd 4, 1) = ⊥ :=
      coordSubspace_eq_bot_of_forall_ne fun a ↦ by fin_cases a <;> decide
    exact ⟨fun ⟨_, hne⟩ ↦ absurd hb hne,
      fun h ↦ by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h; revert h; decide⟩
  · have hb : coordSubspace ℚ (fun a ↦ (ospModelGroupDeg a, ospModelParityDeg a))
        (Multiplicative.ofAdd 5, 1) = ⊥ :=
      coordSubspace_eq_bot_of_forall_ne fun a ↦ by fin_cases a <;> decide
    exact ⟨fun ⟨_, hne⟩ ↦ absurd hb hne,
      fun h ↦ by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h; revert h; decide⟩
  · exact ⟨fun _ ↦ Or.inr rfl,
      fun _ ↦ ⟨by decide, coordSubspace_ne_bot_of_eq (K := ℚ) (4 : Fin 5) rfl⟩⟩

/-- `OspModel` has symmetric `G`-support (`2⁻¹ = 5` in parity `0`; `1⁻¹ = 6` in parity `1`). -/
instance instIsSymmetricSupportOspModel :
    IsSymmetricSupport ospModelParity ospModelGrading where
  inv_mem := fun {i g} hg ↦ by
    rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
    · rw [paritySupport_zero_ospModel] at hg ⊢
      rcases hg with rfl | rfl
      · exact Or.inr (by decide)
      · exact Or.inl (by decide)
    · rw [paritySupport_one_ospModel] at hg ⊢
      rcases hg with rfl | rfl
      · exact Or.inr (by decide)
      · exact Or.inl (by decide)

/-- `OspModel` has maximal length (every `ospModelGroupDeg` fiber on `Fin 5` is a singleton). -/
instance instIsMaximalLengthOspModel :
    IsMaximalLength ospModelParity ospModelGrading where
  finite_piece := fun _ _ _ ↦ inferInstance
  finrank_piece_le_one := fun g _ i ↦ by
    rw [coordSubspace_inf_eq]
    refine (finite_and_finrank_coordSubspace_le_one fun a b ha hb ↦ ?_).2
    have hdeg : ospModelGroupDeg a = ospModelGroupDeg b :=
      (congrArg Prod.fst ha).trans (congrArg Prod.fst hb).symm
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert hdeg; decide)

/-- `OspModel` is `Σ_G`-multiplicative over `Multiplicative (ZMod 7)`. -/
instance instIsSupportMultiplicativeOspModel :
    IsSupportMultiplicative ospModelParity ospModelGrading where
  bracket_ne_bot := fun {i j g g'} hg hg' hmul ↦ by
    have hg1 := paritySupport_subset_support ospModelParity ospModelGrading i hg
    have hg1' := paritySupport_subset_support ospModelParity ospModelGrading j hg'
    rw [support_ospModelGrading] at hg1 hg1' hmul
    have hne_of_basis : ∀ (a b c : Fin 5),
        e5 a ∈ ospModelGrading g ⊓ ospModelParity i →
        e5 b ∈ ospModelGrading g' ⊓ ospModelParity j →
        ospModelBracket (e5 a) (e5 b) c ≠ 0 →
        bracketSubmodule ospModelParity (ospModelGrading g ⊓ ospModelParity i)
          (ospModelGrading g' ⊓ ospModelParity j) ≠ ⊥ := fun a b c ha hb hnz hbot ↦ by
      have hm := bracket_mem_bracketSubmodule ospModelParity ha hb
      rw [hbot, Submodule.mem_bot] at hm
      exact hnz (congrFun hm c)
    rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
    · rw [paritySupport_zero_ospModel] at hg hg'
      rcases hg with rfl | rfl <;> rcases hg' with rfl | rfl <;>
        (exfalso; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmul;
          revert hmul; decide)
    · rw [paritySupport_zero_ospModel] at hg
      rw [paritySupport_one_ospModel] at hg'
      rcases hg with rfl | rfl <;> rcases hg' with rfl | rfl
      · exfalso; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmul; revert hmul; decide
      · exact hne_of_basis 1 4 3
          ⟨single_mem_coordSubspace ospModelGroupDeg 1 1,
            single_mem_coordSubspace ospModelParityDeg 1 1⟩
          ⟨single_mem_coordSubspace ospModelGroupDeg 4 1,
            single_mem_coordSubspace ospModelParityDeg 4 1⟩
          (by simp [e5])
      · exact hne_of_basis 2 3 4
          ⟨single_mem_coordSubspace ospModelGroupDeg 2 1,
            single_mem_coordSubspace ospModelParityDeg 2 1⟩
          ⟨single_mem_coordSubspace ospModelGroupDeg 3 1,
            single_mem_coordSubspace ospModelParityDeg 3 1⟩
          (by simp [e5])
      · exfalso; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmul; revert hmul; decide
    · rw [paritySupport_one_ospModel] at hg
      rw [paritySupport_zero_ospModel] at hg'
      rcases hg with rfl | rfl <;> rcases hg' with rfl | rfl
      · exfalso; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmul; revert hmul; decide
      · exact hne_of_basis 3 2 4
          ⟨single_mem_coordSubspace ospModelGroupDeg 3 1,
            single_mem_coordSubspace ospModelParityDeg 3 1⟩
          ⟨single_mem_coordSubspace ospModelGroupDeg 2 1,
            single_mem_coordSubspace ospModelParityDeg 2 1⟩
          (by simp [e5])
      · exact hne_of_basis 4 1 3
          ⟨single_mem_coordSubspace ospModelGroupDeg 4 1,
            single_mem_coordSubspace ospModelParityDeg 4 1⟩
          ⟨single_mem_coordSubspace ospModelGroupDeg 1 1,
            single_mem_coordSubspace ospModelParityDeg 1 1⟩
          (by simp [e5])
      · exfalso; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmul; revert hmul; decide
    · rw [paritySupport_one_ospModel] at hg hg'
      rcases hg with rfl | rfl <;> rcases hg' with rfl | rfl
      · exact hne_of_basis 3 3 1
          ⟨single_mem_coordSubspace ospModelGroupDeg 3 1,
            single_mem_coordSubspace ospModelParityDeg 3 1⟩
          ⟨single_mem_coordSubspace ospModelGroupDeg 3 1,
            single_mem_coordSubspace ospModelParityDeg 3 1⟩
          (by simp [e5])
      · exfalso; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmul; revert hmul; decide
      · exfalso; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmul; revert hmul; decide
      · exact hne_of_basis 4 4 2
          ⟨single_mem_coordSubspace ospModelGroupDeg 4 1,
            single_mem_coordSubspace ospModelParityDeg 4 1⟩
          ⟨single_mem_coordSubspace ospModelGroupDeg 4 1,
            single_mem_coordSubspace ospModelParityDeg 4 1⟩
          (by simp [e5])

/-- `OspModel` has trivial center `centerSubmodule = ⊥`. -/
theorem centerSubmodule_ospModel_eq_bot :
    LieSuperalgebra.centerSubmodule ospModelParity = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  rw [LieSuperalgebra.mem_centerSubmodule_iff] at hx
  have hH := hx (e5 0)
  have hE := hx (e5 1)
  have hx1 : x 1 = 0 := by
    have hv : ospModelBracket x (e5 0) 1 = 0 := congrFun hH 1
    simpa [e5] using hv
  have hx2 : x 2 = 0 := by
    have hv : ospModelBracket x (e5 0) 2 = 0 := congrFun hH 2
    simpa [e5] using hv
  have hx3 : x 3 = 0 := by
    have hv : ospModelBracket x (e5 0) 3 = 0 := congrFun hH 3
    simpa [e5] using hv
  have hx4 : x 4 = 0 := by
    have hv : ospModelBracket x (e5 0) 4 = 0 := congrFun hH 4
    simpa [e5] using hv
  have hx0 : x 0 = 0 := by
    have hv : ospModelBracket x (e5 1) 1 = 0 := congrFun hE 1
    simpa [e5, hx1, hx3] using hv
  ext a
  fin_cases a <;> assumption

/-- `OspModel` satisfies `𝔏 1 = supportOneSubmodule`. -/
theorem one_eq_supportOneSubmodule_ospModel :
    ospModelGrading 1 = supportOneSubmodule ospModelParity ospModelGrading := by
  refine le_antisymm ?_ (supportOneSubmodule_le_one ospModelParity ospModelGrading)
  intro x hx1
  have hx_eq : x = x 0 • e5 0 := by
    ext a
    fin_cases a
    · simp [e5]
    · simpa [e5] using hx1 1 (by decide)
    · simpa [e5] using hx1 2 (by decide)
    · simpa [e5] using hx1 3 (by decide)
    · simpa [e5] using hx1 4 (by decide)
  rw [hx_eq]
  refine Submodule.smul_mem _ (x 0) ?_
  have he0 : e5 0 = LieSuperalgebra.bracket ospModelParity (e5 1) (e5 2) := by
    ext a
    change e5 0 a = ospModelBracket (e5 1) (e5 2) a
    fin_cases a <;> simp [e5]
  rw [he0, supportOneSubmodule_def]
  have hm1 : e5 1 ∈ ospModelGrading (Multiplicative.ofAdd 2) :=
    single_mem_coordSubspace ospModelGroupDeg 1 1
  have hm2 : e5 2 ∈ ospModelGrading (Multiplicative.ofAdd 2)⁻¹ :=
    single_mem_coordSubspace ospModelGroupDeg 2 1
  have hsup : Multiplicative.ofAdd 2 ∈ support ospModelGrading := by
    rw [support_ospModelGrading]; simp
  have hle : bracketSubmodule ospModelParity
      (ospModelGrading (Multiplicative.ofAdd 2))
      (ospModelGrading (Multiplicative.ofAdd 2)⁻¹) ≤
      ⨆ g ∈ support ospModelGrading,
        bracketSubmodule ospModelParity (ospModelGrading g) (ospModelGrading g⁻¹) :=
    le_iSup₂_of_le (Multiplicative.ofAdd 2) hsup le_rfl
  exact hle (bracket_mem_bracketSubmodule ospModelParity hm1 hm2)

/-- All `4` elements of `support ospModelGrading` are `Σ_G`-connected. -/
theorem isConnected_support_ospModel :
    ∀ g₁ ∈ support ospModelGrading, ∀ g₂ ∈ support ospModelGrading,
      IsConnected (support ospModelGrading) g₁ g₂ := by
  have hinv : ∀ x ∈ support ospModelGrading, x⁻¹ ∈ support ospModelGrading :=
    fun _ hx ↦ IsSymmetricSupport.inv_mem_support ospModelParity hx
  have h1_mem : Multiplicative.ofAdd 1 ∈ support ospModelGrading := by
    rw [support_ospModelGrading]; simp
  have h2_mem : Multiplicative.ofAdd 2 ∈ support ospModelGrading := by
    rw [support_ospModelGrading]; simp
  have h12 : IsConnected (support ospModelGrading)
      (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 2) :=
    isConnected_of_mul_mem h1_mem h1_mem
      (by rwa [show (Multiplicative.ofAdd 1 : Multiplicative (ZMod 7)) *
        Multiplicative.ofAdd 1 = Multiplicative.ofAdd 2 by decide])
  have h16 : IsConnected (support ospModelGrading)
      (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 6) := by
    simpa [show (Multiplicative.ofAdd 1 : Multiplicative (ZMod 7))⁻¹ =
      Multiplicative.ofAdd 6 by decide] using
        isConnected_inv h1_mem (hinv _ h1_mem)
  have h15 : IsConnected (support ospModelGrading)
      (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 5) :=
    isConnected_trans hinv h12 (by
      simpa [show (Multiplicative.ofAdd 2 : Multiplicative (ZMod 7))⁻¹ =
        Multiplicative.ofAdd 5 by decide] using
          isConnected_inv h2_mem (hinv _ h2_mem))
  have hfrom1 : ∀ g ∈ support ospModelGrading,
      IsConnected (support ospModelGrading) (Multiplicative.ofAdd 1) g := by
    intro g hg
    rw [support_ospModelGrading] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact isConnected_refl h1_mem
    · exact h12
    · exact h15
    · exact h16
  intro g₁ hg₁ g₂ hg₂
  exact isConnected_trans hinv (isConnected_symm hinv (hfrom1 g₁ hg₁)) (hfrom1 g₂ hg₂)

/-- `OspModel` is gr-simple (`IsGrSimple ospModelParity ospModelGrading`). -/
theorem isGrSimple_ospModel :
    IsGrSimple ospModelParity ospModelGrading := by
  have hcard : 2 < (support ospModelGrading).encard := by
    rw [support_ospModelGrading]
    rw [Set.encard_insert_of_notMem (by
          simp only [Set.mem_insert_iff, EmbeddingLike.apply_eq_iff_eq, Set.mem_singleton_iff,
            not_or]; decide),
      Set.encard_insert_of_notMem (by
          simp only [Set.mem_insert_iff, EmbeddingLike.apply_eq_iff_eq, Set.mem_singleton_iff,
            not_or]; decide),
      Set.encard_pair (by decide)]
    norm_num
  rcases isGrSimple_or_eq_sup_grSimple_of_encard_gt_two
      centerSubmodule_ospModel_eq_bot one_eq_supportOneSubmodule_ospModel
      isConnected_support_ospModel hcard with hsimple | ⟨_, _, _, _, _, _, _, _, _, hone_bot, _⟩
  · exact hsimple
  · exfalso
    exact coordSubspace_ne_bot_of_eq (K := ℚ) (0 : Fin 5) rfl hone_bot

end OspModel

/-! ### 2. Joint non-vacuity witness (`OspModel × SmallModel`) for `\label{teo4}` -/

section JointWitnessTeo4

/-- Parity assignment `Sum.elim ospModelParityDeg smallModelParityDeg` on `Fin 5 ⊕ Fin 3`. -/
def jointWitnessParityDeg : Fin 5 ⊕ Fin 3 → ZMod 2 :=
  Sum.elim ospModelParityDeg smallModelParityDeg

/-- Group-degree assignment on `Fin 5 ⊕ Fin 3` into `Multiplicative (ZMod 7 × ZMod 2)`. -/
def jointWitnessGroupDeg : Fin 5 ⊕ Fin 3 → Multiplicative (ZMod 7 × ZMod 2) :=
  sumProdGroupDeg ospModelGroupDeg smallModelGroupDeg

/-- `ZMod 2`-grading on `(Fin 5 ⊕ Fin 3) → ℚ` for `OspModel × SmallModel`. -/
abbrev jointWitnessParity : ZMod 2 → Submodule ℚ (Fin 5 ⊕ Fin 3 → ℚ) :=
  coordSubspace ℚ jointWitnessParityDeg

/-- `Multiplicative (ZMod 7 × ZMod 2)`-grading on `(Fin 5 ⊕ Fin 3) → ℚ`. -/
abbrev jointWitnessGrading :
    Multiplicative (ZMod 7 × ZMod 2) → Submodule ℚ (Fin 5 ⊕ Fin 3 → ℚ) :=
  coordSubspace ℚ jointWitnessGroupDeg

/-- Lie superalgebra instance on `OspModel × SmallModel` (`(Fin 5 ⊕ Fin 3) → ℚ`). -/
instance jointWitnessLieSuperalgebra : LieSuperalgebra ℚ jointWitnessParity :=
  sumLieSuperalgebra ospModelParityDeg smallModelParityDeg

/-- `OspModel × SmallModel` is a compatible `Multiplicative (ZMod 7 × ZMod 2)`-graded Lie
superalgebra. -/
instance instIsGroupGradedJointWitness :
    IsGroupGraded jointWitnessParity jointWitnessGrading :=
  isGroupGraded_sumProd ospModelParityDeg smallModelParityDeg
    ospModelGroupDeg smallModelGroupDeg

/-- Helper characterizing `coordSubspace ℚ d w ≠ ⊥` on `Fin 5 ⊕ Fin 3`. -/
private lemma coordSubspace_sum_ne_bot_iff {γ : Type*}
    (d : Fin 5 ⊕ Fin 3 → γ) (w : γ) :
    coordSubspace ℚ d w ≠ ⊥ ↔ ∃ s : Fin 5 ⊕ Fin 3, d s = w := by
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    exact hne (coordSubspace_eq_bot_of_forall_ne hall)
  · rintro ⟨s, hs⟩
    exact coordSubspace_ne_bot_of_eq (K := ℚ) s hs

/-- Explicit `G`-support of `OspModel × SmallModel`:
`{(1, 0), (2, 0), (5, 0), (6, 0), (0, 1)}` in `Multiplicative (ZMod 7 × ZMod 2)`. -/
theorem support_jointWitnessGrading :
    support jointWitnessGrading =
      {Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (2, 0),
        Multiplicative.ofAdd (5, 0), Multiplicative.ofAdd (6, 0),
        Multiplicative.ofAdd (0, 1)} := by
  ext g
  rw [mem_support_iff, coordSubspace_sum_ne_bot_iff]
  have hg_eq : g = Multiplicative.ofAdd (g.toAdd.1, g.toAdd.2) := rfl
  rw [hg_eq]
  generalize g.toAdd.1 = z1
  generalize g.toAdd.2 = z2
  fin_cases z1 <;> fin_cases z2 <;> decide

/-- Explicit parity-`0` support `{(2, 0), (5, 0), (0, 1)}` of `OspModel × SmallModel`. -/
private lemma paritySupport_zero_jointWitness :
    paritySupport jointWitnessParity jointWitnessGrading 0 =
      {Multiplicative.ofAdd (2, 0), Multiplicative.ofAdd (5, 0),
        Multiplicative.ofAdd (0, 1)} := by
  ext g
  rw [mem_paritySupport_iff, coordSubspace_inf_eq, coordSubspace_sum_ne_bot_iff]
  have hg_eq : g = Multiplicative.ofAdd (g.toAdd.1, g.toAdd.2) := rfl
  rw [hg_eq]
  generalize g.toAdd.1 = z1
  generalize g.toAdd.2 = z2
  fin_cases z1 <;> fin_cases z2 <;> decide

/-- Explicit parity-`1` support `{(1, 0), (6, 0), (0, 1)}` of `OspModel × SmallModel`. -/
private lemma paritySupport_one_jointWitness :
    paritySupport jointWitnessParity jointWitnessGrading 1 =
      {Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (6, 0),
        Multiplicative.ofAdd (0, 1)} := by
  ext g
  rw [mem_paritySupport_iff, coordSubspace_inf_eq, coordSubspace_sum_ne_bot_iff]
  have hg_eq : g = Multiplicative.ofAdd (g.toAdd.1, g.toAdd.2) := rfl
  rw [hg_eq]
  generalize g.toAdd.1 = z1
  generalize g.toAdd.2 = z2
  fin_cases z1 <;> fin_cases z2 <;> decide

/-- `OspModel × SmallModel` has symmetric `G`-support. -/
instance instIsSymmetricSupportJointWitness :
    IsSymmetricSupport jointWitnessParity jointWitnessGrading where
  inv_mem := fun {i g} hg ↦ by
    rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
    · rw [paritySupport_zero_jointWitness] at hg ⊢
      rcases hg with rfl | rfl | rfl
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inl (by decide)
      · exact Or.inr (Or.inr (by decide))
    · rw [paritySupport_one_jointWitness] at hg ⊢
      rcases hg with rfl | rfl | rfl
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inl (by decide)
      · exact Or.inr (Or.inr (by decide))

/-- `OspModel × SmallModel` has maximal length. -/
instance instIsMaximalLengthJointWitness :
    IsMaximalLength jointWitnessParity jointWitnessGrading where
  finite_piece := fun _ _ _ ↦ inferInstance
  finrank_piece_le_one := fun g hg i ↦ by
    rw [coordSubspace_inf_eq]
    refine (finite_and_finrank_coordSubspace_le_one fun s₁ s₂ ha hb ↦ ?_).2
    have hsup := hg
    rw [support_jointWitnessGrading] at hsup
    rcases hsup with rfl | rfl | rfl | rfl | rfl <;>
      rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases s₁ with a | a <;> rcases s₂ with b | b <;>
      fin_cases a <;> fin_cases b <;>
      first | rfl | (exfalso; revert ha; decide) | (exfalso; revert hb; decide)

/-- `OspModel × SmallModel` is `Σ_G`-multiplicative. -/
instance instIsSupportMultiplicativeJointWitness :
    IsSupportMultiplicative jointWitnessParity jointWitnessGrading where
  bracket_ne_bot := fun {i j g g'} hg hg' hmul ↦ by
    rw [support_jointWitnessGrading] at hmul
    have hne_of_basis : ∀ (s₁ s₂ s₃ : Fin 5 ⊕ Fin 3),
        (Pi.single s₁ (1 : ℚ) : Fin 5 ⊕ Fin 3 → ℚ) ∈
          jointWitnessGrading g ⊓ jointWitnessParity i →
        (Pi.single s₂ (1 : ℚ) : Fin 5 ⊕ Fin 3 → ℚ) ∈
          jointWitnessGrading g' ⊓ jointWitnessParity j →
        LieSuperalgebra.bracket jointWitnessParity
          (Pi.single s₁ 1) (Pi.single s₂ 1) s₃ ≠ 0 →
        bracketSubmodule jointWitnessParity (jointWitnessGrading g ⊓ jointWitnessParity i)
          (jointWitnessGrading g' ⊓ jointWitnessParity j) ≠ ⊥ := fun s₁ s₂ s₃ h₁ h₂ hnz hbot ↦ by
      have hm := bracket_mem_bracketSubmodule jointWitnessParity h₁ h₂
      rw [hbot, Submodule.mem_bot] at hm
      exact hnz (congrFun hm s₃)
    rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
    · rw [paritySupport_zero_jointWitness] at hg hg'
      rcases hg with rfl | rfl | rfl <;> rcases hg' with rfl | rfl | rfl <;>
        (exfalso; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmul;
          revert hmul; decide)
    · rw [paritySupport_zero_jointWitness] at hg
      rw [paritySupport_one_jointWitness] at hg'
      rcases hg with rfl | rfl | rfl <;> rcases hg' with rfl | rfl | rfl
      · exfalso; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmul; revert hmul; decide
      · exact hne_of_basis (Sum.inl 1) (Sum.inl 4) (Sum.inl 3)
          ⟨single_mem_coordSubspace jointWitnessGroupDeg (Sum.inl 1) 1,
            single_mem_coordSubspace jointWitnessParityDeg (Sum.inl 1) 1⟩
          ⟨single_mem_coordSubspace jointWitnessGroupDeg (Sum.inl 4) 1,
            single_mem_coordSubspace jointWitnessParityDeg (Sum.inl 4) 1⟩
          (by
            change ospModelBracket (Pi.single (Sum.inl (1 : Fin 5)) (1 : ℚ) ∘ Sum.inl)
              (Pi.single (Sum.inl (4 : Fin 5)) (1 : ℚ) ∘ Sum.inl) 3 ≠ 0
            simp)
      · exfalso; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmul; revert hmul; decide
      · exact hne_of_basis (Sum.inl 2) (Sum.inl 3) (Sum.inl 4)
          ⟨single_mem_coordSubspace jointWitnessGroupDeg (Sum.inl 2) 1,
            single_mem_coordSubspace jointWitnessParityDeg (Sum.inl 2) 1⟩
          ⟨single_mem_coordSubspace jointWitnessGroupDeg (Sum.inl 3) 1,
            single_mem_coordSubspace jointWitnessParityDeg (Sum.inl 3) 1⟩
          (by
            change ospModelBracket (Pi.single (Sum.inl (2 : Fin 5)) (1 : ℚ) ∘ Sum.inl)
              (Pi.single (Sum.inl (3 : Fin 5)) (1 : ℚ) ∘ Sum.inl) 4 ≠ 0
            simp)
      · exfalso; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmul; revert hmul; decide
      · exfalso; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmul; revert hmul; decide
      · exfalso; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmul; revert hmul; decide
      · exfalso; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmul; revert hmul; decide
      · exfalso; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmul; revert hmul; decide
    · rw [paritySupport_one_jointWitness] at hg
      rw [paritySupport_zero_jointWitness] at hg'
      rcases hg with rfl | rfl | rfl <;> rcases hg' with rfl | rfl | rfl
      · exfalso; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmul; revert hmul; decide
      · exact hne_of_basis (Sum.inl 3) (Sum.inl 2) (Sum.inl 4)
          ⟨single_mem_coordSubspace jointWitnessGroupDeg (Sum.inl 3) 1,
            single_mem_coordSubspace jointWitnessParityDeg (Sum.inl 3) 1⟩
          ⟨single_mem_coordSubspace jointWitnessGroupDeg (Sum.inl 2) 1,
            single_mem_coordSubspace jointWitnessParityDeg (Sum.inl 2) 1⟩
          (by
            change ospModelBracket (Pi.single (Sum.inl (3 : Fin 5)) (1 : ℚ) ∘ Sum.inl)
              (Pi.single (Sum.inl (2 : Fin 5)) (1 : ℚ) ∘ Sum.inl) 4 ≠ 0
            simp)
      · exfalso; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmul; revert hmul; decide
      · exact hne_of_basis (Sum.inl 4) (Sum.inl 1) (Sum.inl 3)
          ⟨single_mem_coordSubspace jointWitnessGroupDeg (Sum.inl 4) 1,
            single_mem_coordSubspace jointWitnessParityDeg (Sum.inl 4) 1⟩
          ⟨single_mem_coordSubspace jointWitnessGroupDeg (Sum.inl 1) 1,
            single_mem_coordSubspace jointWitnessParityDeg (Sum.inl 1) 1⟩
          (by
            change ospModelBracket (Pi.single (Sum.inl (4 : Fin 5)) (1 : ℚ) ∘ Sum.inl)
              (Pi.single (Sum.inl (1 : Fin 5)) (1 : ℚ) ∘ Sum.inl) 3 ≠ 0
            simp)
      · exfalso; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmul; revert hmul; decide
      · exfalso; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmul; revert hmul; decide
      · exfalso; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmul; revert hmul; decide
      · exfalso; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmul; revert hmul; decide
      · exfalso; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmul; revert hmul; decide
    · rw [paritySupport_one_jointWitness] at hg hg'
      rcases hg with rfl | rfl | rfl <;> rcases hg' with rfl | rfl | rfl
      · exact hne_of_basis (Sum.inl 3) (Sum.inl 3) (Sum.inl 1)
          ⟨single_mem_coordSubspace jointWitnessGroupDeg (Sum.inl 3) 1,
            single_mem_coordSubspace jointWitnessParityDeg (Sum.inl 3) 1⟩
          ⟨single_mem_coordSubspace jointWitnessGroupDeg (Sum.inl 3) 1,
            single_mem_coordSubspace jointWitnessParityDeg (Sum.inl 3) 1⟩
          (by
            change ospModelBracket (Pi.single (Sum.inl (3 : Fin 5)) (1 : ℚ) ∘ Sum.inl)
              (Pi.single (Sum.inl (3 : Fin 5)) (1 : ℚ) ∘ Sum.inl) 1 ≠ 0
            simp)
      · exfalso; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmul; revert hmul; decide
      · exfalso; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmul; revert hmul; decide
      · exfalso; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmul; revert hmul; decide
      · exact hne_of_basis (Sum.inl 4) (Sum.inl 4) (Sum.inl 2)
          ⟨single_mem_coordSubspace jointWitnessGroupDeg (Sum.inl 4) 1,
            single_mem_coordSubspace jointWitnessParityDeg (Sum.inl 4) 1⟩
          ⟨single_mem_coordSubspace jointWitnessGroupDeg (Sum.inl 4) 1,
            single_mem_coordSubspace jointWitnessParityDeg (Sum.inl 4) 1⟩
          (by
            change ospModelBracket (Pi.single (Sum.inl (4 : Fin 5)) (1 : ℚ) ∘ Sum.inl)
              (Pi.single (Sum.inl (4 : Fin 5)) (1 : ℚ) ∘ Sum.inl) 2 ≠ 0
            simp)
      · exfalso; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmul; revert hmul; decide
      · exfalso; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmul; revert hmul; decide
      · exfalso; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmul; revert hmul; decide
      · exfalso; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmul; revert hmul; decide

/-- `OspModel × SmallModel` has trivial center `centerSubmodule = ⊥`. -/
theorem centerSubmodule_jointWitness_eq_bot :
    LieSuperalgebra.centerSubmodule jointWitnessParity = ⊥ :=
  centerSubmodule_sumLieSuperalgebra_eq_bot ospModelParityDeg smallModelParityDeg
    centerSubmodule_ospModel_eq_bot centerSubmodule_smallModel_eq_bot

/-- `OspModel × SmallModel` satisfies `𝔏 1 = supportOneSubmodule`. -/
theorem one_eq_supportOneSubmodule_jointWitness :
    jointWitnessGrading 1 =
      supportOneSubmodule jointWitnessParity jointWitnessGrading := by
  refine le_antisymm ?_ (supportOneSubmodule_le_one jointWitnessParity jointWitnessGrading)
  intro x hx1
  let bL : Fin 5 ⊕ Fin 3 → ℚ := Pi.single (Sum.inl 0) 1
  let bR : Fin 5 ⊕ Fin 3 → ℚ := Pi.single (Sum.inr 0) 1
  have hx_eq : x = x (Sum.inl 0) • bL + x (Sum.inr 0) • bR := by
    ext (a | b)
    · fin_cases a
      · simp [bL, bR]
      · simpa [bL, bR] using hx1 (Sum.inl 1) (by decide)
      · simpa [bL, bR] using hx1 (Sum.inl 2) (by decide)
      · simpa [bL, bR] using hx1 (Sum.inl 3) (by decide)
      · simpa [bL, bR] using hx1 (Sum.inl 4) (by decide)
    · fin_cases b
      · simp [bL, bR]
      · simpa [bL, bR] using hx1 (Sum.inr 1) (by decide)
      · simpa [bL, bR] using hx1 (Sum.inr 2) (by decide)
  rw [hx_eq]
  refine add_mem (Submodule.smul_mem _ (x (Sum.inl 0)) ?_)
    (Submodule.smul_mem _ (x (Sum.inr 0)) ?_)
  · have hbL : bL = LieSuperalgebra.bracket jointWitnessParity
        (Pi.single (Sum.inl 1) 1) (Pi.single (Sum.inl 2) 1) := by
      ext (a | b)
      · change bL (Sum.inl a) =
          ospModelBracket (Pi.single (Sum.inl 1) (1 : ℚ) ∘ Sum.inl)
            (Pi.single (Sum.inl 2) (1 : ℚ) ∘ Sum.inl) a
        fin_cases a <;> simp [bL]
      · change bL (Sum.inr b) =
          smallModelBracket (Pi.single (Sum.inl 1) (1 : ℚ) ∘ Sum.inr)
            (Pi.single (Sum.inl 2) (1 : ℚ) ∘ Sum.inr) b
        fin_cases b <;> simp [bL]
    rw [hbL, supportOneSubmodule_def]
    have hm1 : (Pi.single (Sum.inl 1) (1 : ℚ) : Fin 5 ⊕ Fin 3 → ℚ) ∈
        jointWitnessGrading (Multiplicative.ofAdd (2, 0)) :=
      single_mem_coordSubspace jointWitnessGroupDeg (Sum.inl 1) 1
    have hm2 : (Pi.single (Sum.inl 2) (1 : ℚ) : Fin 5 ⊕ Fin 3 → ℚ) ∈
        jointWitnessGrading (Multiplicative.ofAdd (2, 0))⁻¹ :=
      single_mem_coordSubspace jointWitnessGroupDeg (Sum.inl 2) 1
    have hsup : Multiplicative.ofAdd (2, 0) ∈ support jointWitnessGrading := by
      rw [support_jointWitnessGrading]; simp
    have hle : bracketSubmodule jointWitnessParity
        (jointWitnessGrading (Multiplicative.ofAdd (2, 0)))
        (jointWitnessGrading (Multiplicative.ofAdd (2, 0))⁻¹) ≤
        ⨆ g ∈ support jointWitnessGrading,
          bracketSubmodule jointWitnessParity (jointWitnessGrading g)
            (jointWitnessGrading g⁻¹) :=
      le_iSup₂_of_le (Multiplicative.ofAdd (2, 0)) hsup le_rfl
    exact hle (bracket_mem_bracketSubmodule jointWitnessParity hm1 hm2)
  · have hbR : bR = LieSuperalgebra.bracket jointWitnessParity
        (Pi.single (Sum.inr 1) 1) (Pi.single (Sum.inr 2) 1) := by
      ext (a | b)
      · change bR (Sum.inl a) =
          ospModelBracket (Pi.single (Sum.inr 1) (1 : ℚ) ∘ Sum.inl)
            (Pi.single (Sum.inr 2) (1 : ℚ) ∘ Sum.inl) a
        fin_cases a <;> simp [bR]
      · change bR (Sum.inr b) =
          smallModelBracket (Pi.single (Sum.inr 1) (1 : ℚ) ∘ Sum.inr)
            (Pi.single (Sum.inr 2) (1 : ℚ) ∘ Sum.inr) b
        fin_cases b <;> simp [bR]
    rw [hbR, supportOneSubmodule_def]
    have hm1 : (Pi.single (Sum.inr 1) (1 : ℚ) : Fin 5 ⊕ Fin 3 → ℚ) ∈
        jointWitnessGrading (Multiplicative.ofAdd (0, 1)) :=
      single_mem_coordSubspace jointWitnessGroupDeg (Sum.inr 1) 1
    have hm2 : (Pi.single (Sum.inr 2) (1 : ℚ) : Fin 5 ⊕ Fin 3 → ℚ) ∈
        jointWitnessGrading (Multiplicative.ofAdd (0, 1))⁻¹ :=
      single_mem_coordSubspace jointWitnessGroupDeg (Sum.inr 2) 1
    have hsup : Multiplicative.ofAdd (0, 1) ∈ support jointWitnessGrading := by
      rw [support_jointWitnessGrading]; simp
    have hle : bracketSubmodule jointWitnessParity
        (jointWitnessGrading (Multiplicative.ofAdd (0, 1)))
        (jointWitnessGrading (Multiplicative.ofAdd (0, 1))⁻¹) ≤
        ⨆ g ∈ support jointWitnessGrading,
          bracketSubmodule jointWitnessParity (jointWitnessGrading g)
            (jointWitnessGrading g⁻¹) :=
      le_iSup₂_of_le (Multiplicative.ofAdd (0, 1)) hsup le_rfl
    exact hle (bracket_mem_bracketSubmodule jointWitnessParity hm1 hm2)

/-- In any graded-ideal family `I_Q` of `OspModel × SmallModel` whose supremum is `⊤`, not every
`I_Q q` can belong to `IsSmallSupportNonSimple`: some `I_Q q` must contain the `(1, 0)`-piece and
hence `(1, 0), (2, 0), (6, 0)` in its support (`encard ≥ 3`). -/
private lemma not_iSup_eq_top_of_forall_smallSupport {Q_idx : Type*}
    (I_Q : Q_idx → Submodule ℚ (Fin 5 ⊕ Fin 3 → ℚ))
    (hIQ : ∀ q, IsGradedIdeal jointWitnessParity jointWitnessGrading (I_Q q))
    (hpropQ : ∀ q,
      let _ := Superalgebra.decompositionSubGrading jointWitnessParity (hIQ q).isGradedSubmodule
      let _ := decompositionSubGroupGrading jointWitnessGrading (hIQ q).isHomogeneous
      let hbr : ∀ x ∈ I_Q q, ∀ y ∈ I_Q q,
          LieSuperalgebra.bracket jointWitnessParity x y ∈ I_Q q :=
        fun _ hx y _ ↦ (hIQ q).bracket_mem_right hx y
      let _ := LieSuperalgebra.subalgebra jointWitnessParity (hIQ q).isGradedSubmodule hbr
      IsSmallSupportNonSimple (Superalgebra.subGrading jointWitnessParity (I_Q q))
        (subGroupGrading jointWitnessGrading (I_Q q))) :
    (⨆ q, I_Q q) ≠ ⊤ := by
  intro hQ_top
  let vX : Fin 5 ⊕ Fin 3 → ℚ := Pi.single (Sum.inl 3) 1
  have hvX_mem : vX ∈ ⨆ q, I_Q q := hQ_top ▸ Submodule.mem_top
  have hex_q : ∃ q : Q_idx, I_Q q ⊓ jointWitnessGrading (Multiplicative.ofAdd (1, 0)) ≠ ⊥ := by
    by_contra hall_bot
    push Not at hall_bot
    let ker10 : Submodule ℚ (Fin 5 ⊕ Fin 3 → ℚ) :=
      { carrier := {z | (coordProj ℚ jointWitnessGroupDeg (Multiplicative.ofAdd (1, 0)) z :
            Fin 5 ⊕ Fin 3 → ℚ) = 0}
        zero_mem' := by simp
        add_mem' := fun ha hb ↦ by
          change (coordProj ℚ jointWitnessGroupDeg _ (_ + _) : Fin 5 ⊕ Fin 3 → ℚ) = 0
          rw [map_add, Submodule.coe_add, ha, hb, add_zero]
        smul_mem' := fun r z hz ↦ by
          change (coordProj ℚ jointWitnessGroupDeg _ (r • z) : Fin 5 ⊕ Fin 3 → ℚ) = 0
          rw [map_smul, SetLike.val_smul, hz, smul_zero] }
    have hle_ker : (⨆ q, I_Q q) ≤ ker10 := by
      refine iSup_le fun q z hz ↦ ?_
      have hmem_inf : (coordProj ℚ jointWitnessGroupDeg (Multiplicative.ofAdd (1, 0)) z :
          Fin 5 ⊕ Fin 3 → ℚ) ∈ I_Q q ⊓ jointWitnessGrading (Multiplicative.ofAdd (1, 0)) := by
        refine ⟨?_, (coordProj ℚ jointWitnessGroupDeg _ z).2⟩
        have hm := (hIQ q).isHomogeneous (Multiplicative.ofAdd (1, 0)) hz
        rwa [decompose_coordSubspace_apply] at hm
      exact (Submodule.mem_bot ℚ).mp (hall_bot q ▸ hmem_inf)
    have hv0 : (coordProj ℚ jointWitnessGroupDeg (Multiplicative.ofAdd (1, 0)) vX :
        Fin 5 ⊕ Fin 3 → ℚ) (Sum.inl 3) = 0 := congrFun (hle_ker hvX_mem) (Sum.inl 3)
    have hdeg3 : jointWitnessGroupDeg (Sum.inl 3) = Multiplicative.ofAdd (1, 0) := rfl
    simp [vX, hdeg3] at hv0
  rcases hex_q with ⟨q, hq_ne⟩
  obtain ⟨z, ⟨hzQ, hz_deg⟩, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hq_ne
  have hz_coord : z (Sum.inl 3) ≠ 0 := by
    intro h0
    apply hz0
    ext s
    by_cases hs : s = Sum.inl 3
    · subst hs; exact h0
    · refine hz_deg s fun heq ↦ hs ?_
      rcases s with a | a <;> fin_cases a <;>
        first | rfl | (exfalso; revert heq; decide)
  have hvX_Q : vX ∈ I_Q q := by
    let c : ℚ := z (Sum.inl 3)
    have hc : c ≠ 0 := hz_coord
    have hz_eq : z = c • vX := by
      ext s
      by_cases hs : s = Sum.inl 3
      · subst hs; simp [c, vX]
      · have h0s : z s = 0 := hz_deg s fun heq ↦ hs (by
          rcases s with a | a <;> fin_cases a <;>
            first | rfl | (exfalso; revert heq; decide))
        simp [vX, Pi.single_eq_of_ne hs, h0s]
    have hsm : c⁻¹ • z ∈ I_Q q := Submodule.smul_mem (I_Q q) c⁻¹ hzQ
    rwa [hz_eq, smul_smul, inv_mul_cancel₀ hc, one_smul] at hsm
  have hvE_Q : (Pi.single (Sum.inl 1) (1 : ℚ) : Fin 5 ⊕ Fin 3 → ℚ) ∈ I_Q q := by
    have hbr := (hIQ q).bracket_mem_right hvX_Q vX
    have heq_br : LieSuperalgebra.bracket jointWitnessParity vX vX =
        (2 : ℚ) • (Pi.single (Sum.inl 1) (1 : ℚ) : Fin 5 ⊕ Fin 3 → ℚ) := by
      ext (a | b)
      · change ospModelBracket (vX ∘ Sum.inl) (vX ∘ Sum.inl) a = _
        fin_cases a <;> simp [vX]
      · change smallModelBracket (vX ∘ Sum.inr) (vX ∘ Sum.inr) b = _
        fin_cases b <;> simp [vX]
    rw [heq_br] at hbr
    simpa using Submodule.smul_mem (I_Q q) (2⁻¹ : ℚ) hbr
  have hvY_Q : (Pi.single (Sum.inl 4) (1 : ℚ) : Fin 5 ⊕ Fin 3 → ℚ) ∈ I_Q q := by
    have hbr := (hIQ q).bracket_mem_right hvX_Q (Pi.single (Sum.inl 2) 1)
    have heq_br : LieSuperalgebra.bracket jointWitnessParity vX (Pi.single (Sum.inl 2) 1) =
        -(Pi.single (Sum.inl 4) (1 : ℚ) : Fin 5 ⊕ Fin 3 → ℚ) := by
      ext (a | b)
      · change ospModelBracket (vX ∘ Sum.inl) (Pi.single (Sum.inl 2) (1 : ℚ) ∘ Sum.inl) a = _
        fin_cases a <;> simp [vX]
      · change smallModelBracket (vX ∘ Sum.inr) (Pi.single (Sum.inl 2) (1 : ℚ) ∘ Sum.inr) b = _
        fin_cases b <;> simp [vX]
    rw [heq_br] at hbr
    simpa using neg_mem hbr
  have hmem_sup : ∀ (s : Fin 5 ⊕ Fin 3) (g : Multiplicative (ZMod 7 × ZMod 2)),
      (Pi.single s (1 : ℚ) : Fin 5 ⊕ Fin 3 → ℚ) ∈ I_Q q →
      jointWitnessGroupDeg s = g → g ≠ 1 →
      g ∈ support (subGroupGrading jointWitnessGrading (I_Q q)) := fun s g hsQ hsg hg1 ↦ by
    rw [mem_support_subGroupGrading_iff]
    refine ⟨hg1, fun hb ↦ ?_⟩
    have hm : (Pi.single s (1 : ℚ) : Fin 5 ⊕ Fin 3 → ℚ) ∈
        I_Q q ⊓ jointWitnessGrading g :=
      ⟨hsQ, hsg ▸ single_mem_coordSubspace jointWitnessGroupDeg s 1⟩
    have h0 : (Pi.single s (1 : ℚ) : Fin 5 ⊕ Fin 3 → ℚ) s = 0 :=
      congrFun ((Submodule.mem_bot ℚ).mp (hb ▸ hm)) s
    simp at h0
  have hs1 : Multiplicative.ofAdd (1, 0) ∈
      support (subGroupGrading jointWitnessGrading (I_Q q)) :=
    hmem_sup (Sum.inl 3) _ hvX_Q rfl (by decide)
  have hs2 : Multiplicative.ofAdd (2, 0) ∈
      support (subGroupGrading jointWitnessGrading (I_Q q)) :=
    hmem_sup (Sum.inl 1) _ hvE_Q rfl (by decide)
  have hs6 : Multiplicative.ofAdd (6, 0) ∈
      support (subGroupGrading jointWitnessGrading (I_Q q)) :=
    hmem_sup (Sum.inl 4) _ hvY_Q rfl (by decide)
  have hsub : ({Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (2, 0),
      Multiplicative.ofAdd (6, 0)} : Set (Multiplicative (ZMod 7 × ZMod 2))) ⊆
      support (subGroupGrading jointWitnessGrading (I_Q q)) := by
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact hs1
    · exact hs2
    · exact hs6
  have hge3 : 3 ≤ (support (subGroupGrading jointWitnessGrading (I_Q q))).encard := by
    calc (3 : ℕ∞)
        = ({Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (2, 0),
            Multiplicative.ofAdd (6, 0)} : Set (Multiplicative (ZMod 7 × ZMod 2))).encard := by
          rw [Set.encard_insert_of_notMem (by
                simp only [Set.mem_insert_iff, EmbeddingLike.apply_eq_iff_eq,
                  Set.mem_singleton_iff, not_or]; decide),
            Set.encard_pair (by decide)]
          norm_num
      _ ≤ _ := Set.encard_le_encard hsub
  have hq_small := hpropQ q
  dsimp only at hq_small
  rcases hq_small with h2 | h3 | h4
  · rw [h2.1] at hge3; norm_num at hge3
  · rw [h3.1] at hge3; norm_num at hge3
  · rw [h4.1] at hge3; norm_num at hge3

/-- Ambient kernel of evaluation at `Sum.inr 1` on `(Fin 5 ⊕ Fin 3) → ℚ`. -/
private abbrev kerInrOne : Submodule ℚ (Fin 5 ⊕ Fin 3 → ℚ) :=
  LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 5 ⊕ Fin 3 ↦ ℚ) (Sum.inr 1))

/-- `kerInrOne` is homogeneous under `jointWitnessGrading`. -/
private lemma isHomogeneous_kerInrOne :
    DirectSum.SetLike.IsHomogeneous jointWitnessGrading kerInrOne := by
  intro g x hx
  rw [LinearMap.mem_ker, LinearMap.proj_apply] at hx ⊢
  rw [decompose_coordSubspace_apply, coe_coordProj_apply]
  split_ifs
  · exact hx
  · rfl

/-- `kerInrOne` is a `ZMod 2`-graded submodule under `jointWitnessParity`. -/
private lemma isGradedSubmodule_kerInrOne :
    Superalgebra.IsGradedSubmodule jointWitnessParity kerInrOne := by
  intro i x hx
  rw [LinearMap.mem_ker, LinearMap.proj_apply] at hx ⊢
  change ((DirectSum.decompose jointWitnessParity x i : _) : Fin 5 ⊕ Fin 3 → ℚ) (Sum.inr 1) = 0
  rw [decompose_coordSubspace_apply, coe_coordProj_apply]
  split_ifs
  · exact hx
  · rfl

/-- In any graded-ideal family `I_K` of `OspModel × SmallModel` whose supremum is `⊤`, not every
`I_K k` can be gr-simple with connected `G`-support: some `I_K k` must intersect the `(0, 1)`-piece,
restricting its support to `{(0, 1)}` and making `kerInrOne.comap (I_K k).subtype` a graded ideal
containing `[I_K k, I_K k]` whose triviality or totality contradicts `IsGrSimple.derived_ne_bot`. -/
private lemma not_iSup_eq_top_of_forall_grSimple_connected {K_idx : Type*}
    (I_K : K_idx → Submodule ℚ (Fin 5 ⊕ Fin 3 → ℚ))
    (hIK : ∀ k, IsGradedIdeal jointWitnessParity jointWitnessGrading (I_K k))
    (hpropK : ∀ k,
      let _ := Superalgebra.decompositionSubGrading jointWitnessParity (hIK k).isGradedSubmodule
      let _ := decompositionSubGroupGrading jointWitnessGrading (hIK k).isHomogeneous
      let hbr : ∀ x ∈ I_K k, ∀ y ∈ I_K k,
          LieSuperalgebra.bracket jointWitnessParity x y ∈ I_K k :=
        fun _ hx y _ ↦ (hIK k).bracket_mem_right hx y
      let _ := LieSuperalgebra.subalgebra jointWitnessParity (hIK k).isGradedSubmodule hbr
      IsGrSimple (Superalgebra.subGrading jointWitnessParity (I_K k))
          (subGroupGrading jointWitnessGrading (I_K k)) ∧
        ∀ g₁ ∈ support (subGroupGrading jointWitnessGrading (I_K k)),
          ∀ g₂ ∈ support (subGroupGrading jointWitnessGrading (I_K k)),
            IsConnected (support (subGroupGrading jointWitnessGrading (I_K k))) g₁ g₂) :
    (⨆ k, I_K k) ≠ ⊤ := by
  intro hK_top
  let vU0 : Fin 5 ⊕ Fin 3 → ℚ := Pi.single (Sum.inr 1) 1
  have hvU0_mem : vU0 ∈ ⨆ k, I_K k := hK_top ▸ Submodule.mem_top
  have hex_k : ∃ k : K_idx, I_K k ⊓ jointWitnessGrading (Multiplicative.ofAdd (0, 1)) ≠ ⊥ := by
    by_contra hall_bot
    push Not at hall_bot
    let ker01 : Submodule ℚ (Fin 5 ⊕ Fin 3 → ℚ) :=
      { carrier := {z | (coordProj ℚ jointWitnessGroupDeg (Multiplicative.ofAdd (0, 1)) z :
            Fin 5 ⊕ Fin 3 → ℚ) = 0}
        zero_mem' := by simp
        add_mem' := fun ha hb ↦ by
          change (coordProj ℚ jointWitnessGroupDeg _ (_ + _) : Fin 5 ⊕ Fin 3 → ℚ) = 0
          rw [map_add, Submodule.coe_add, ha, hb, add_zero]
        smul_mem' := fun r z hz ↦ by
          change (coordProj ℚ jointWitnessGroupDeg _ (r • z) : Fin 5 ⊕ Fin 3 → ℚ) = 0
          rw [map_smul, SetLike.val_smul, hz, smul_zero] }
    have hle_ker : (⨆ k, I_K k) ≤ ker01 := by
      refine iSup_le fun k z hz ↦ ?_
      have hmem_inf : (coordProj ℚ jointWitnessGroupDeg (Multiplicative.ofAdd (0, 1)) z :
          Fin 5 ⊕ Fin 3 → ℚ) ∈ I_K k ⊓ jointWitnessGrading (Multiplicative.ofAdd (0, 1)) := by
        refine ⟨?_, (coordProj ℚ jointWitnessGroupDeg _ z).2⟩
        have hm := (hIK k).isHomogeneous (Multiplicative.ofAdd (0, 1)) hz
        rwa [decompose_coordSubspace_apply] at hm
      exact (Submodule.mem_bot ℚ).mp (hall_bot k ▸ hmem_inf)
    have hv0 : (coordProj ℚ jointWitnessGroupDeg (Multiplicative.ofAdd (0, 1)) vU0 :
        Fin 5 ⊕ Fin 3 → ℚ) (Sum.inr 1) = 0 := congrFun (hle_ker hvU0_mem) (Sum.inr 1)
    have hdeg_inr1 : jointWitnessGroupDeg (Sum.inr 1) = Multiplicative.ofAdd (0, 1) := rfl
    simp [vU0, hdeg_inr1] at hv0
  rcases hex_k with ⟨k, hk_ne⟩
  have hk_01_sup : Multiplicative.ofAdd (0, 1) ∈
      support (subGroupGrading jointWitnessGrading (I_K k)) := by
    rw [mem_support_subGroupGrading_iff]
    exact ⟨by decide, hk_ne⟩
  obtain ⟨hk_simple, hk_conn⟩ := hpropK k
  have hsup_only_01 : ∀ g ∈ support (subGroupGrading jointWitnessGrading (I_K k)),
      g = Multiplicative.ofAdd (0, 1) := by
    intro g hg
    have hconn_g := hk_conn (Multiplicative.ofAdd (0, 1)) hk_01_sup g hg
    have hsub_sup : support (subGroupGrading jointWitnessGrading (I_K k)) ⊆
        support jointWitnessGrading := fun x hx ↦ by
      rw [mem_support_subGroupGrading_iff] at hx
      exact ⟨hx.1, fun hb ↦ hx.2 (by rw [hb, inf_bot_eq])⟩
    rcases hconn_g with ⟨_, _, gs, hne_gs, hmem_gs, hhead_gs, hpref_gs, hprod_gs⟩
    cases gs with
    | nil => exact absurd rfl hne_gs
    | cons a t =>
      have ha : a = Multiplicative.ofAdd (0, 1) := by simpa using hhead_gs
      subst ha
      cases t with
      | nil =>
        simp only [List.prod_cons, List.prod_nil, mul_one] at hprod_gs
        rcases hprod_gs with hp | hp
        · exact hp.symm
        · have hinv01 : (Multiplicative.ofAdd (0, 1) : Multiplicative (ZMod 7 × ZMod 2))⁻¹ =
              Multiplicative.ofAdd (0, 1) := by decide
          exact inv_injective (hp.symm.trans hinv01.symm)
      | cons b rest =>
        exfalso
        have hb_sup : b ∈ support jointWitnessGrading :=
          hsub_sup (hmem_gs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        have hab_sup : Multiplicative.ofAdd (0, 1) * b ∈ support jointWitnessGrading := by
          by_cases hrest : rest = []
          · subst hrest
            simp only [List.prod_cons, List.prod_nil, mul_one] at hprod_gs
            rcases hprod_gs with hp | hp
            · exact hp ▸ hsub_sup hg
            · have hginv : g⁻¹ ∈ support jointWitnessGrading :=
                IsSymmetricSupport.inv_mem_support jointWitnessParity (hsub_sup hg)
              exact hp ▸ hginv
          · have hlt : 2 < (Multiplicative.ofAdd (0, 1) :: b :: rest).length := by
              cases rest with
              | nil => exact absurd rfl hrest
              | cons _ _ => simp
            have hp2 := hpref_gs 2 (by omega) hlt
            simpa [List.take_succ_cons, List.prod_cons] using hsub_sup hp2
        rw [support_jointWitnessGrading] at hb_sup hab_sup
        rcases hb_sup with rfl | rfl | rfl | rfl | rfl <;>
          (simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hab_sup;
            revert hab_sup; decide)
  have hIK_inl0 : ∀ z ∈ I_K k, ∀ a : Fin 5, z (Sum.inl a) = 0 := by
    intro z hzK
    have ha_ne0 : ∀ a : Fin 5, a ≠ 0 → z (Sum.inl a) = 0 := fun a ha0 ↦ by
      let g := jointWitnessGroupDeg (Sum.inl a)
      have hg1 : g ≠ 1 := by fin_cases a <;> first | exact absurd rfl ha0 | decide
      have hg_ne01 : g ≠ Multiplicative.ofAdd (0, 1) := by fin_cases a <;> decide
      have hbot_g : I_K k ⊓ jointWitnessGrading g = ⊥ := by
        by_contra hnb
        have hgs : g ∈ support (subGroupGrading jointWitnessGrading (I_K k)) := by
          rw [mem_support_subGroupGrading_iff]; exact ⟨hg1, hnb⟩
        exact hg_ne01 (hsup_only_01 g hgs)
      have hm : (coordProj ℚ jointWitnessGroupDeg g z : Fin 5 ⊕ Fin 3 → ℚ) ∈
          I_K k ⊓ jointWitnessGrading g := by
        refine ⟨?_, (coordProj ℚ jointWitnessGroupDeg g z).2⟩
        have hm0 := (hIK k).isHomogeneous g hzK
        rwa [decompose_coordSubspace_apply] at hm0
      have hz_proj0 : (coordProj ℚ jointWitnessGroupDeg g z : Fin 5 ⊕ Fin 3 → ℚ) (Sum.inl a) =
          0 := congrFun ((Submodule.mem_bot ℚ).mp (hbot_g ▸ hm)) (Sum.inl a)
      simpa [g] using hz_proj0
    intro a
    by_cases ha0 : a = 0
    · subst ha0
      have hbrE : LieSuperalgebra.bracket jointWitnessParity z (Pi.single (Sum.inl 1) 1) ∈
          I_K k := (hIK k).bracket_mem_right hzK _
      have hbr_zero :
          LieSuperalgebra.bracket jointWitnessParity z (Pi.single (Sum.inl 1) 1) (Sum.inl 1) =
            0 := by
        have hbot_20 : I_K k ⊓ jointWitnessGrading (Multiplicative.ofAdd (2, 0)) = ⊥ := by
          by_contra hnb
          have hgs : Multiplicative.ofAdd (2, 0) ∈
              support (subGroupGrading jointWitnessGrading (I_K k)) := by
            rw [mem_support_subGroupGrading_iff]; exact ⟨by decide, hnb⟩
          exact absurd (hsup_only_01 _ hgs) (by decide)
        have hbr_deg : LieSuperalgebra.bracket jointWitnessParity z (Pi.single (Sum.inl 1) 1) ∈
            jointWitnessGrading (Multiplicative.ofAdd (2, 0)) := by
          intro s hs
          cases s with
          | inl a' =>
            change ospModelBracket (z ∘ Sum.inl) (Pi.single (Sum.inl 1) (1 : ℚ) ∘ Sum.inl) a' = 0
            have hz2 := ha_ne0 2 (by decide)
            have hz3 := ha_ne0 3 (by decide)
            have hz4 := ha_ne0 4 (by decide)
            fin_cases a'
            · simp [hz2, hz3, hz4]
            · exfalso; exact hs rfl
            · simp [hz2, hz4]
            · simp [hz3, hz4]
            · simp [hz3, hz4]
          | inr b' =>
            change smallModelBracket (z ∘ Sum.inr) (Pi.single (Sum.inl 1) (1 : ℚ) ∘ Sum.inr) b' =
              0
            fin_cases b' <;> simp
        exact congrFun ((Submodule.mem_bot ℚ).mp (hbot_20 ▸ ⟨hbrE, hbr_deg⟩)) (Sum.inl 1)
      change ospModelBracket (z ∘ Sum.inl) (Pi.single (Sum.inl 1) (1 : ℚ) ∘ Sum.inl) 1 = 0
        at hbr_zero
      have hz3 := ha_ne0 3 (by decide)
      simpa [hz3] using hbr_zero
    · exact ha_ne0 a ha0
  let _ := Superalgebra.decompositionSubGrading jointWitnessParity (hIK k).isGradedSubmodule
  let _ := decompositionSubGroupGrading jointWitnessGrading (hIK k).isHomogeneous
  let hbrK : ∀ x ∈ I_K k, ∀ y ∈ I_K k,
      LieSuperalgebra.bracket jointWitnessParity x y ∈ I_K k :=
    fun _ hx y _ ↦ (hIK k).bracket_mem_right hx y
  let _ := LieSuperalgebra.subalgebra jointWitnessParity (hIK k).isGradedSubmodule hbrK
  let M : Submodule ℚ ↥(I_K k) := kerInrOne.comap (I_K k).subtype
  have hbr_in_M : ∀ x y : ↥(I_K k),
      LieSuperalgebra.bracket (Superalgebra.subGrading jointWitnessParity (I_K k)) x y ∈ M := by
    intro x y
    change smallModelBracket
      ((x : Fin 5 ⊕ Fin 3 → ℚ) ∘ Sum.inr) ((y : Fin 5 ⊕ Fin 3 → ℚ) ∘ Sum.inr) 1 = 0
    exact smallModelBracket_apply_one _ _
  have hM_ideal : IsGradedIdeal (Superalgebra.subGrading jointWitnessParity (I_K k))
      (subGroupGrading jointWitnessGrading (I_K k)) M := by
    refine ⟨fun x _ y ↦ hbr_in_M x y, fun g x hx ↦ ?_, fun i x hx ↦ ?_⟩
    · rw [Submodule.mem_comap, Submodule.coe_subtype,
        coe_decompose_subGroupGrading jointWitnessGrading (I_K k) g x]
      exact isHomogeneous_kerInrOne g hx
    · rw [Submodule.mem_comap, Submodule.coe_subtype,
        Superalgebra.coe_proj_subGrading jointWitnessParity i x]
      exact isGradedSubmodule_kerInrOne i (x : Fin 5 ⊕ Fin 3 → ℚ) hx
  rcases hk_simple.eq_bot_or_eq_top M hM_ideal with hM_bot | hM_top
  · apply hk_simple.derived_ne_bot
    rw [eq_bot_iff, ← hM_bot]
    exact Submodule.span_le.mpr fun z hz ↦ by
      rcases hz with ⟨x, y, rfl⟩
      exact hbr_in_M x y
  · apply hk_simple.derived_ne_bot
    rw [eq_bot_iff]
    refine Submodule.span_le.mpr fun z hz ↦ ?_
    rcases hz with ⟨x, y, rfl⟩
    change _ = 0
    apply Subtype.ext
    have hxM : x ∈ M := hM_top ▸ Submodule.mem_top
    have hyM : y ∈ M := hM_top ▸ Submodule.mem_top
    have hx1_0 : (x : Fin 5 ⊕ Fin 3 → ℚ) (Sum.inr 1) = 0 := hxM
    have hy1_0 : (y : Fin 5 ⊕ Fin 3 → ℚ) (Sum.inr 1) = 0 := hyM
    ext (a | b)
    · exact hIK_inl0 _ (hbrK x x.2 y y.2) a
    · change smallModelBracket
        ((x : Fin 5 ⊕ Fin 3 → ℚ) ∘ Sum.inr) ((y : Fin 5 ⊕ Fin 3 → ℚ) ∘ Sum.inr) b = 0
      fin_cases b <;> simp [hx1_0, hy1_0]

/-- Intended-domain joint non-vacuity witness for `\label{teo4}`: `OspModel × SmallModel` on
`(Fin 5 ⊕ Fin 3) → ℚ` satisfies all hypotheses of
`exists_grSimple_and_smallSupport_decomposition`, and in the resulting global decomposition
`L = (⨁_{k ∈ K_idx} I_k) ⊕ (⨁_{q ∈ Q_idx} I_q)`, **both** index types `K_idx` (gr-simple summands)
and `Q_idx` (non-gr-simple small-support summands) are simultaneously nonempty. -/
theorem nonvacuity_teo4_both_summands_nonempty :
    ∃ (K_idx Q_idx : Type)
      (I_K : K_idx → Submodule ℚ (Fin 5 ⊕ Fin 3 → ℚ))
      (I_Q : Q_idx → Submodule ℚ (Fin 5 ⊕ Fin 3 → ℚ))
      (hIK : ∀ k, IsGradedIdeal jointWitnessParity jointWitnessGrading (I_K k))
      (hIQ : ∀ q, IsGradedIdeal jointWitnessParity jointWitnessGrading (I_Q q)),
      Nonempty K_idx ∧
        Nonempty Q_idx ∧
        iSupIndep I_K ∧
        iSupIndep I_Q ∧
        Disjoint (⨆ k, I_K k) (⨆ q, I_Q q) ∧
        (⨆ k, I_K k) ⊔ (⨆ q, I_Q q) = ⊤ ∧
        (∀ k,
          let _ := Superalgebra.decompositionSubGrading jointWitnessParity
            (hIK k).isGradedSubmodule
          let _ := decompositionSubGroupGrading jointWitnessGrading (hIK k).isHomogeneous
          let hbr : ∀ x ∈ I_K k, ∀ y ∈ I_K k,
              LieSuperalgebra.bracket jointWitnessParity x y ∈ I_K k :=
            fun _ hx y _ ↦ (hIK k).bracket_mem_right hx y
          let _ := LieSuperalgebra.subalgebra jointWitnessParity (hIK k).isGradedSubmodule hbr
          IsGrSimple (Superalgebra.subGrading jointWitnessParity (I_K k))
              (subGroupGrading jointWitnessGrading (I_K k)) ∧
            ∀ g₁ ∈ support (subGroupGrading jointWitnessGrading (I_K k)),
              ∀ g₂ ∈ support (subGroupGrading jointWitnessGrading (I_K k)),
                IsConnected (support (subGroupGrading jointWitnessGrading (I_K k))) g₁ g₂) ∧
        (∀ q,
          let _ := Superalgebra.decompositionSubGrading jointWitnessParity
            (hIQ q).isGradedSubmodule
          let _ := decompositionSubGroupGrading jointWitnessGrading (hIQ q).isHomogeneous
          let hbr : ∀ x ∈ I_Q q, ∀ y ∈ I_Q q,
              LieSuperalgebra.bracket jointWitnessParity x y ∈ I_Q q :=
            fun _ hx y _ ↦ (hIQ q).bracket_mem_right hx y
          let _ := LieSuperalgebra.subalgebra jointWitnessParity (hIQ q).isGradedSubmodule hbr
          IsSmallSupportNonSimple (Superalgebra.subGrading jointWitnessParity (I_Q q))
            (subGroupGrading jointWitnessGrading (I_Q q))) ∧
        (∀ q q', q ≠ q' → bracketSubmodule jointWitnessParity (I_Q q) (I_Q q') = ⊥) := by
  obtain ⟨K_idx, Q_idx, I_K, I_Q, hIK, hIQ, hindK, hindQ, hdisj, htop, hpropK, hpropQ, hcommQ⟩ :=
    exists_grSimple_and_smallSupport_decomposition jointWitnessParity jointWitnessGrading
      centerSubmodule_jointWitness_eq_bot one_eq_supportOneSubmodule_jointWitness
  have hneK : Nonempty K_idx := by
    by_contra hempK
    rw [not_nonempty_iff] at hempK
    have hK_bot : (⨆ k, I_K k) = ⊥ := by simp
    have hQ_top : (⨆ q, I_Q q) = ⊤ := by rwa [hK_bot, bot_sup_eq] at htop
    exact not_iSup_eq_top_of_forall_smallSupport I_Q hIQ hpropQ hQ_top
  have hneQ : Nonempty Q_idx := by
    by_contra hempQ
    rw [not_nonempty_iff] at hempQ
    have hQ_bot : (⨆ q, I_Q q) = ⊥ := by simp
    have hK_top : (⨆ k, I_K k) = ⊤ := by rwa [hQ_bot, sup_bot_eq] at htop
    exact not_iSup_eq_top_of_forall_grSimple_connected I_K hIK hpropK hK_top
  exact ⟨K_idx, Q_idx, I_K, I_Q, hIK, hIQ, hneK, hneQ, hindK, hindQ, hdisj, htop,
    hpropK, hpropQ, hcommQ⟩

end JointWitnessTeo4

end Papers.arxiv_2403_08494
