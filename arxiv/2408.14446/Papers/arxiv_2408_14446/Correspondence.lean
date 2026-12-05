module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vadim Gorin, Richard Kenyon, "Six-vertex
   model with rare corners and random restricted permutations", arXiv:2408.14446,
   https://arxiv.org/abs/2408.14446. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14446.SixVertex

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Correspondence Between Six-Vertex Configurations, Permutations, and Height Functions

This module formalizes in Lean with standard axioms Section 2.3 (`Between the six-vertex and
permutation points of view`) together with Definition 2.5 (`Definition_Height_function`) and the
explicit density formula (`eq_def_permuton`) of Gorin–Kenyon (`arXiv:2408.14446`):

1. **Theorem 2.11 (`Theorem_correspondence`)**: explicit equivalence
   `degenerateSixVertexEquivRestrictedPerm` between `DegenerateSixVertexConfig X Y I` and
   `{σ : Equiv.Perm (Fin N) // IsRestrictedPerm X Y I σ}` for any convex array `I`, deterministic
   outside-corner extension `outsideCornerVertexType` with `σ`-independent weight
   `outsideCornerWeight`, exact weight identity
   `degenerateSixVertexWeight_eq_const_mul_mallowsWeight`, and probability preservation
   `theorem_correspondence` with `q = b^2 / a^2`.
2. **Definition 2.5 & Proposition 2.13 (`Definition_Height_function`,
   `Proposition_Height_to_Permuton`)**: canonical full-square DWBC extension
   `SixVertexConfig.extendFullSquare`, dual-lattice height function `sixVertexHeight` with
   horizontal and vertical edge-crossing step identities and boundary configuration-independence,
   Lebesgue density `permPermutonDensity` (`eq_def_permuton`), and `proposition_height_to_permuton`.

## Main declarations

* `Papers.arxiv_2408_14446.fullSquareVertexType`,
  `Papers.arxiv_2408_14446.degenerateConfigOfRestrictedPerm`,
  `Papers.arxiv_2408_14446.degenerateSixVertexEquivRestrictedPerm`,
  `Papers.arxiv_2408_14446.outsideCornerVertexType`,
  `Papers.arxiv_2408_14446.degenerateSixVertexWeight_eq_const_mul_mallowsWeight`,
  `Papers.arxiv_2408_14446.theorem_correspondence`: Theorem 2.11 bijection and measure equality.
* `Papers.arxiv_2408_14446.SixVertexConfig.extendFullSquare`,
  `Papers.arxiv_2408_14446.sixVertexHeight`,
  `Papers.arxiv_2408_14446.permPermutonDensity`,
  `Papers.arxiv_2408_14446.permHeightFun_eq_integral_permPermutonDensity`,
  `Papers.arxiv_2408_14446.proposition_height_to_permuton`: Definition 2.5, equation (5), and
  Proposition 2.13.

## Source correspondence

Corresponds to `6v_perm4.tex` (`arXiv:2408.14446v1`):
* `\label{Definition_Height_function}`: `SixVertexConfig.extendFullSquare`, `sixVertexHeight`.
* `\label{eq_def_permuton}`: `permPermutonDensity`, `permHeightFun_eq_integral_permPermutonDensity`.
* `\label{Theorem_correspondence}`: `degenerateSixVertexEquivRestrictedPerm`,
  `theorem_correspondence`.
* `\label{Proposition_Height_to_Permuton}`, `\label{eq_height_to_permuton}`:
  `proposition_height_to_permuton`.

## Formalization Notes

None (all results hold verbatim for every `IsConvexArray I`).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2408_14446

/-! ### 1. Bijection Between Degenerate Six-Vertex Configurations and Restricted Permutations -/

/-- Full-square (`Fin N × Fin N`) six-vertex assignment associated to a permutation
`σ : Equiv.Perm (Fin N)` under Domain Wall Boundary Conditions (`6v_perm4.tex:338-346`). -/
def fullSquareVertexType {N : ℕ} (σ : Equiv.Perm (Fin N)) (p : Fin N × Fin N) : SixVertexType :=
  if p.1 = σ p.2 then .type5
  else if σ p.2 < p.1 ∧ p.2 < σ.symm p.1 then .type1
  else if p.1 < σ p.2 ∧ σ.symm p.1 < p.2 then .type2
  else if p.1 < σ p.2 then .type3
  else .type4

/-- Definitional unfolding of `fullSquareVertexType`. -/
theorem fullSquareVertexType_def {N : ℕ} (σ : Equiv.Perm (Fin N)) (p : Fin N × Fin N) :
    fullSquareVertexType σ p =
      if p.1 = σ p.2 then .type5
      else if σ p.2 < p.1 ∧ p.2 < σ.symm p.1 then .type1
      else if p.1 < σ p.2 ∧ σ.symm p.1 < p.2 then .type2
      else if p.1 < σ p.2 then .type3
      else .type4 := rfl

/-- Exact edge occupancies of `fullSquareVertexType σ p` in terms of `σ` and `σ.symm`. -/
theorem edges_fullSquareVertexType {N : ℕ} (σ : Equiv.Perm (Fin N)) (p : Fin N × Fin N) :
    (fullSquareVertexType σ p).edges =
      (decide (p.1 ≤ σ p.2), decide (p.1.val + 1 ≤ (σ p.2).val),
       decide (σ.symm p.1 < p.2), decide ((σ.symm p.1).val < p.2.val + 1)) := by
  rw [fullSquareVertexType_def]
  have hiff : p.1 = σ p.2 ↔ σ.symm p.1 = p.2 :=
    ⟨fun h ↦ by rw [h, σ.symm_apply_apply], fun h ↦ by rw [← h, σ.apply_symm_apply]⟩
  by_cases h1 : p.1 = σ p.2
  · simp [h1, SixVertexType.edges_def]
  · have h2 : σ.symm p.1 ≠ p.2 := fun h ↦ h1 (hiff.mpr h)
    rcases lt_or_gt_of_ne h1 with hx | hx <;> rcases lt_or_gt_of_ne h2 with hy | hy
    · have hlt1 : p.1.val + 1 ≤ (σ p.2).val := Nat.succ_le_of_lt hx
      have hlt2 : (σ.symm p.1).val < p.2.val + 1 := Nat.lt_succ_of_le hy.le
      simp [h1, hx, hx.not_gt, hy, hy.not_gt, SixVertexType.edges_def, hlt1, hlt2, hx.le]
    · have hlt1 : p.1.val + 1 ≤ (σ p.2).val := Nat.succ_le_of_lt hx
      have hnlt2 : ¬ (σ.symm p.1).val < p.2.val + 1 := by omega
      simp [h1, hx, hx.not_gt, hy.not_gt, SixVertexType.edges_def, hlt1, hnlt2, hx.le]
    · have hnlt1 : ¬ p.1.val + 1 ≤ (σ p.2).val := by omega
      have hlt2 : (σ.symm p.1).val < p.2.val + 1 := Nat.lt_succ_of_le hy.le
      simp [h1, hx, hx.not_gt, hy, hy.not_gt, hnlt1, hlt2, SixVertexType.edges_def, not_le.mpr hx]
    · have hnlt1 : ¬ p.1.val + 1 ≤ (σ p.2).val := by omega
      have hnlt2 : ¬ (σ.symm p.1).val < p.2.val + 1 := by omega
      simp [h1, hx, hy, hy.not_gt, hnlt1, hnlt2, SixVertexType.edges_def, not_le.mpr hx]

/-- `fullSquareVertexType σ p` never produces `.type6`, and produces `.type5` iff `p.1 = σ p.2`. -/
theorem fullSquareVertexType_ne_type6_and_eq_type5_iff {N : ℕ} (σ : Equiv.Perm (Fin N))
    (p : Fin N × Fin N) :
    fullSquareVertexType σ p ≠ .type6 ∧ (fullSquareVertexType σ p = .type5 ↔ p.1 = σ p.2) := by
  rw [fullSquareVertexType_def]
  split_ifs with h1 <;> simp [h1]

/-- Restricting `fullSquareVertexType σ` to `Ω^{X,Y,I}` on a convex array `I` for a restricted
permutation `σ` yields a valid `DegenerateSixVertexConfig X Y I`. -/
def degenerateConfigOfRestrictedPerm {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    {I : Matrix (Fin k) (Fin l) Bool} (hI : IsConvexArray I) (σ : Equiv.Perm (Fin N))
    (hσ : IsRestrictedPerm X Y I σ) : DegenerateSixVertexConfig X Y I where
  toSixVertexConfig :=
    { vtype := fun p ↦ fullSquareVertexType σ p.1
      horiz_compat := fun p q hxy hy ↦ by
        have hr : (fullSquareVertexType σ p.1).rightEdge =
            decide (p.1.1.val + 1 ≤ (σ p.1.2).val) :=
          congrArg (fun e ↦ e.2.1) (edges_fullSquareVertexType σ p.1)
        have hl : (fullSquareVertexType σ q.1).leftEdge = decide (q.1.1 ≤ σ q.1.2) :=
          congrArg Prod.fst (edges_fullSquareVertexType σ q.1)
        rw [hr, hl]
        congr 1
        exact propext ⟨fun h ↦ Fin.le_def.mpr (hxy ▸ hy ▸ h),
          fun h ↦ hy.symm ▸ hxy.symm ▸ Fin.le_def.mp h⟩
      vert_compat := fun p q hx hxy ↦ by
        have ht : (fullSquareVertexType σ p.1).topEdge =
            decide ((σ.symm p.1.1).val < p.1.2.val + 1) :=
          congrArg (fun e ↦ e.2.2.2) (edges_fullSquareVertexType σ p.1)
        have hb : (fullSquareVertexType σ q.1).bottomEdge = decide (σ.symm q.1.1 < q.1.2) :=
          congrArg (fun e ↦ e.2.2.1) (edges_fullSquareVertexType σ q.1)
        rw [ht, hb]
        congr 1
        exact propext ⟨fun h ↦ Fin.lt_def.mpr (hxy ▸ hx ▸ h),
          fun h ↦ hx.symm ▸ hxy.symm ▸ Fin.lt_def.mp h⟩
      left_bdry := fun p hleft_out ↦ by
        have hl : (fullSquareVertexType σ p.1).leftEdge = decide (p.1.1 ≤ σ p.1.2) :=
          congrArg Prod.fst (edges_fullSquareVertexType σ p.1)
        rw [hl, decide_eq_true_eq]
        obtain ⟨ha, hb⟩ := (inDiscreteDomain_row_iff X Y hI p.1.1 p.1.2).mp p.2
        have hmin_eq : p.1.1.val = X (rowMin I hI (Y.blockOf p.1.2)).castSucc := by
          by_contra hne
          have hgt : X (rowMin I hI (Y.blockOf p.1.2)).castSucc < p.1.1.val :=
            lt_of_le_of_ne ha (Ne.symm hne)
          let x' : Fin N := ⟨p.1.1.val - 1, by omega⟩
          exact hleft_out x' (by dsimp [x']; omega)
            ((inDiscreteDomain_row_iff X Y hI x' p.1.2).mpr ⟨by dsimp [x']; omega,
              by dsimp [x']; omega⟩)
        refine ⟨fun _ x' hx' ↦ Fin.le_def.mpr
          (hmin_eq ▸ ((inDiscreteDomain_row_iff X Y hI x' p.1.2).mp hx').1),
          fun h ↦ h (σ p.1.2) (hσ p.1.2)⟩
      right_bdry := fun p hright_out ↦ by
        have hr : (fullSquareVertexType σ p.1).rightEdge =
            decide (p.1.1.val + 1 ≤ (σ p.1.2).val) :=
          congrArg (fun e ↦ e.2.1) (edges_fullSquareVertexType σ p.1)
        rw [hr, decide_eq_false_iff_not]
        obtain ⟨_, hb⟩ := (inDiscreteDomain_row_iff X Y hI p.1.1 p.1.2).mp p.2
        obtain ⟨_, hleN⟩ := row_interval_bounds X Y hI p.1.2
        have hmax_eq : p.1.1.val + 1 = X (rowMax I hI (Y.blockOf p.1.2)).succ := by
          by_contra hne
          have hlt : p.1.1.val + 1 < X (rowMax I hI (Y.blockOf p.1.2)).succ :=
            lt_of_le_of_ne hb hne
          let x' : Fin N := ⟨p.1.1.val + 1, by omega⟩
          exact hright_out x' rfl
            ((inDiscreteDomain_row_iff X Y hI x' p.1.2).mpr ⟨by dsimp [x']; omega, hlt⟩)
        have hσ_lt := ((inDiscreteDomain_row_iff X Y hI (σ p.1.2) p.1.2).mp (hσ p.1.2)).2
        omega
      bottom_bdry := fun p hbot_out ↦ by
        have hb_edge : (fullSquareVertexType σ p.1).bottomEdge = decide (σ.symm p.1.1 < p.1.2) :=
          congrArg (fun e ↦ e.2.2.1) (edges_fullSquareVertexType σ p.1)
        rw [hb_edge, decide_eq_false_iff_not, Fin.lt_def]
        obtain ⟨ha, hb⟩ := (inDiscreteDomain_col_iff X Y hI p.1.1 p.1.2).mp p.2
        have hmin_eq : p.1.2.val = Y (colMin I hI (X.blockOf p.1.1)).castSucc := by
          by_contra hne
          have hgt : Y (colMin I hI (X.blockOf p.1.1)).castSucc < p.1.2.val :=
            lt_of_le_of_ne ha (Ne.symm hne)
          let y' : Fin N := ⟨p.1.2.val - 1, by omega⟩
          exact hbot_out y' (by dsimp [y']; omega)
            ((inDiscreteDomain_col_iff X Y hI p.1.1 y').mpr ⟨by dsimp [y']; omega,
              by dsimp [y']; omega⟩)
        have hmem_symm : inDiscreteDomain X Y I (p.1.1, σ.symm p.1.1) := by
          simpa using hσ (σ.symm p.1.1)
        have hsymm_ge := ((inDiscreteDomain_col_iff X Y hI p.1.1 (σ.symm p.1.1)).mp hmem_symm).1
        omega
      top_bdry := fun p htop_out ↦ by
        have ht_edge : (fullSquareVertexType σ p.1).topEdge =
            decide ((σ.symm p.1.1).val < p.1.2.val + 1) :=
          congrArg (fun e ↦ e.2.2.2) (edges_fullSquareVertexType σ p.1)
        rw [ht_edge, decide_eq_true_eq]
        obtain ⟨_, hb⟩ := (inDiscreteDomain_col_iff X Y hI p.1.1 p.1.2).mp p.2
        obtain ⟨_, hleN⟩ := col_interval_bounds X Y hI p.1.1
        have hmax_eq : p.1.2.val + 1 = Y (colMax I hI (X.blockOf p.1.1)).succ := by
          by_contra hne
          have hlt : p.1.2.val + 1 < Y (colMax I hI (X.blockOf p.1.1)).succ :=
            lt_of_le_of_ne hb hne
          let y' : Fin N := ⟨p.1.2.val + 1, by omega⟩
          exact htop_out y' rfl
            ((inDiscreteDomain_col_iff X Y hI p.1.1 y').mpr ⟨by dsimp [y']; omega, hlt⟩)
        have hmem_symm : inDiscreteDomain X Y I (p.1.1, σ.symm p.1.1) := by
          simpa using hσ (σ.symm p.1.1)
        have hsymm_lt := ((inDiscreteDomain_col_iff X Y hI p.1.1 (σ.symm p.1.1)).mp hmem_symm).2
        refine ⟨fun _ y' hy' ↦ ?_, fun _ ↦ by omega⟩
        have hy'_lt := ((inDiscreteDomain_col_iff X Y hI p.1.1 y').mp hy').2
        exact Fin.le_def.mpr (by omega) }
  no_type6 := fun p ↦ (fullSquareVertexType_ne_type6_and_eq_type5_iff σ p.1).1

/-- Definitional unfolding of `degenerateConfigOfRestrictedPerm` on vertex types. -/
theorem degenerateConfigOfRestrictedPerm_def {k l N : ℕ} (X : DiscreteGrid k N)
    (Y : DiscreteGrid l N) {I : Matrix (Fin k) (Fin l) Bool} (hI : IsConvexArray I)
    (σ : Equiv.Perm (Fin N)) (hσ : IsRestrictedPerm X Y I σ) (p : DiscreteDomain X Y I) :
    (degenerateConfigOfRestrictedPerm X Y hI σ hσ).toSixVertexConfig.vtype p =
      fullSquareVertexType σ p.1 := rfl

/-- Restricted permutation extracted from the unique `.type5` vertex in each row and column of a
degenerate six-vertex configuration on a convex domain (`6v_perm4.tex:330`). -/
def permOfDegenerateConfig {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    {I : Matrix (Fin k) (Fin l) Bool} (hI : IsConvexArray I)
    (cfg : DegenerateSixVertexConfig X Y I) :
    {σ : Equiv.Perm (Fin N) // IsRestrictedPerm X Y I σ} :=
  let rowFun : Fin N → Fin N := fun y ↦ (cfg.existsUnique_type5_in_row hI y).choose
  let colFun : Fin N → Fin N := fun x ↦ (cfg.existsUnique_type5_in_col hI x).choose
  have hrow : ∀ y, ∃ hmem : inDiscreteDomain X Y I (rowFun y, y),
      cfg.toSixVertexConfig.vtype ⟨(rowFun y, y), hmem⟩ = .type5 :=
    fun y ↦ (cfg.existsUnique_type5_in_row hI y).choose_spec.1
  have hcol : ∀ x, ∃ hmem : inDiscreteDomain X Y I (x, colFun x),
      cfg.toSixVertexConfig.vtype ⟨(x, colFun x), hmem⟩ = .type5 :=
    fun x ↦ (cfg.existsUnique_type5_in_col hI x).choose_spec.1
  ⟨{ toFun := rowFun
     invFun := colFun
     left_inv := fun y ↦ (cfg.existsUnique_type5_in_col hI (rowFun y)).unique
       (hcol (rowFun y)) (hrow y)
     right_inv := fun x ↦ (cfg.existsUnique_type5_in_row hI (colFun x)).unique
       (hrow (colFun x)) (hcol x) },
   fun y ↦ (hrow y).choose⟩

/-- Definitional evaluation of `permOfDegenerateConfig` via `existsUnique_type5_in_row`. -/
theorem permOfDegenerateConfig_apply_def {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    {I : Matrix (Fin k) (Fin l) Bool} (hI : IsConvexArray I)
    (cfg : DegenerateSixVertexConfig X Y I) (y : Fin N) :
    (permOfDegenerateConfig X Y hI cfg).1 y = (cfg.existsUnique_type5_in_row hI y).choose := rfl

private lemma edges_eq_of_degenerateConfig {k l N : ℕ} (X : DiscreteGrid k N)
    (Y : DiscreteGrid l N) {I : Matrix (Fin k) (Fin l) Bool} (hI : IsConvexArray I)
    (cfg : DegenerateSixVertexConfig X Y I) (p : DiscreteDomain X Y I) :
    (cfg.toSixVertexConfig.vtype p).edges =
      (fullSquareVertexType (permOfDegenerateConfig X Y hI cfg).1 p.1).edges := by
  let σ := (permOfDegenerateConfig X Y hI cfg).1
  have hrow_spec : ∀ y : Fin N, ∃ hmem : inDiscreteDomain X Y I (σ y, y),
      cfg.toSixVertexConfig.vtype ⟨(σ y, y), hmem⟩ = .type5 :=
    fun y ↦ (cfg.existsUnique_type5_in_row hI y).choose_spec.1
  have hrow_uniq : ∀ (x y : Fin N) (hmem : inDiscreteDomain X Y I (x, y)),
      cfg.toSixVertexConfig.vtype ⟨(x, y), hmem⟩ = .type5 ↔ x = σ y := fun x y hmem ↦
    ⟨fun h5 ↦ (cfg.existsUnique_type5_in_row hI y).unique ⟨hmem, h5⟩ (hrow_spec y),
     fun hx ↦ by subst hx; exact (hrow_spec y).choose_spec⟩
  have hLR : (cfg.toSixVertexConfig.vtype p).leftEdge = decide (p.1.1 ≤ σ p.1.2) ∧
      (cfg.toSixVertexConfig.vtype p).rightEdge = decide (p.1.1.val + 1 ≤ (σ p.1.2).val) := by
    set x := p.1.1
    set y := p.1.2
    have hx_ltN : x.val < N := x.isLt
    obtain ⟨hlt, hleN⟩ := row_interval_bounds X Y hI y
    set a := X (rowMin I hI (Y.blockOf y)).castSucc
    obtain ⟨hx_a, hx_b⟩ := (inDiscreteDomain_row_iff X Y hI x y).mp p.2
    obtain ⟨hσ_mem, hσ_5⟩ := hrow_spec y
    obtain ⟨hσ_a, hσ_b⟩ := (inDiscreteDomain_row_iff X Y hI (σ y) y).mp hσ_mem
    by_cases heq : x = σ y
    · have hp_eq : p = ⟨(σ y, y), hσ_mem⟩ := Subtype.ext (Prod.ext heq rfl)
      rw [hp_eq, hσ_5, heq]
      simp [SixVertexType.leftEdge_def, SixVertexType.rightEdge_def, SixVertexType.edges_def]
    · rcases lt_or_gt_of_ne heq with hlt_x | hgt_x
      · have hprop : ∀ d : ℕ, (hd : a + d ≤ x.val) →
            ∀ hmem : inDiscreteDomain X Y I (⟨a + d, Nat.lt_of_le_of_lt hd hx_ltN⟩, y),
              (cfg.toSixVertexConfig.vtype
                ⟨(⟨a + d, Nat.lt_of_le_of_lt hd hx_ltN⟩, y), hmem⟩).leftEdge = true ∧
              (cfg.toSixVertexConfig.vtype
                ⟨(⟨a + d, Nat.lt_of_le_of_lt hd hx_ltN⟩, y), hmem⟩).rightEdge = true := by
          intro d hd
          induction d with
          | zero =>
            intro hmem
            let p0 : DiscreteDomain X Y I := ⟨(⟨a + 0, Nat.lt_of_le_of_lt hd hx_ltN⟩, y), hmem⟩
            have hleft_out : ∀ x' : Fin N, x'.val + 1 = a + 0 →
                ¬ inDiscreteDomain X Y I (x', y) := by
              intro x' _ hm'
              have ha_le := ((inDiscreteDomain_row_iff X Y hI x' y).mp hm').1
              change a ≤ x'.val at ha_le; omega
            have hl : (cfg.toSixVertexConfig.vtype p0).leftEdge = true :=
              (cfg.toSixVertexConfig.left_bdry p0 hleft_out).mpr fun x' hm' ↦
                Fin.le_def.mpr (by
                  have ha_le := ((inDiscreteDomain_row_iff X Y hI x' y).mp hm').1
                  change a ≤ x'.val at ha_le; dsimp [p0]; omega)
            have hne5 : cfg.toSixVertexConfig.vtype p0 ≠ .type5 := fun h5 ↦ by
              have hval := congrArg Fin.val ((hrow_uniq _ y hmem).mp h5)
              dsimp at hval; have hlt_v : x.val < (σ y).val := hlt_x; omega
            have hr : (cfg.toSixVertexConfig.vtype p0).rightEdge = true := by
              revert hl hne5; cases cfg.toSixVertexConfig.vtype p0 <;> decide
            exact ⟨hl, hr⟩
          | succ d ih =>
            intro hmem
            have hd_prev : a + d ≤ x.val := by omega
            have hm_prev : inDiscreteDomain X Y I
                (⟨a + d, Nat.lt_of_le_of_lt hd_prev hx_ltN⟩, y) :=
              (inDiscreteDomain_row_iff X Y hI _ y).mpr ⟨by dsimp; omega, by dsimp; omega⟩
            have hr_prev := (ih hd_prev hm_prev).2
            let p1 : DiscreteDomain X Y I :=
              ⟨(⟨a + (d + 1), Nat.lt_of_le_of_lt hd hx_ltN⟩, y), hmem⟩
            have hcomp := cfg.toSixVertexConfig.horiz_compat
              ⟨(⟨a + d, Nat.lt_of_le_of_lt hd_prev hx_ltN⟩, y), hm_prev⟩ p1
              (by dsimp [p1]; omega) rfl
            have hl : (cfg.toSixVertexConfig.vtype p1).leftEdge = true := hcomp.symm.trans hr_prev
            have hne5 : cfg.toSixVertexConfig.vtype p1 ≠ .type5 := fun h5 ↦ by
              have hval := congrArg Fin.val ((hrow_uniq _ y hmem).mp h5)
              dsimp at hval; have hlt_v : x.val < (σ y).val := hlt_x; omega
            have hr : (cfg.toSixVertexConfig.vtype p1).rightEdge = true := by
              revert hl hne5; cases cfg.toSixVertexConfig.vtype p1 <;> decide
            exact ⟨hl, hr⟩
        have hsum : a + (x.val - a) = x.val := Nat.add_sub_of_le hx_a
        have hmem_x : inDiscreteDomain X Y I (⟨a + (x.val - a), hsum.symm ▸ hx_ltN⟩, y) := by
          convert p.2 using 1; exact Prod.ext (Fin.ext hsum) rfl
        obtain ⟨hl, hr⟩ := hprop (x.val - a) hsum.le hmem_x
        have hp_eq : (⟨(⟨a + (x.val - a), hsum.symm ▸ hx_ltN⟩, y), hmem_x⟩ :
            DiscreteDomain X Y I) = p := Subtype.ext (Prod.ext (Fin.ext hsum) rfl)
        rw [hp_eq] at hl hr
        exact ⟨hl.trans (decide_eq_true hlt_x.le).symm,
          hr.trans (decide_eq_true (Nat.succ_le_of_lt hlt_x)).symm⟩
      · have hprop : ∀ d : ℕ, (hd : (σ y).val + d ≤ x.val) →
            ∀ hmem : inDiscreteDomain X Y I (⟨(σ y).val + d, Nat.lt_of_le_of_lt hd hx_ltN⟩, y),
              (d = 0 → (cfg.toSixVertexConfig.vtype
                ⟨(⟨(σ y).val + d, Nat.lt_of_le_of_lt hd hx_ltN⟩, y), hmem⟩).rightEdge = false) ∧
              (0 < d → (cfg.toSixVertexConfig.vtype
                ⟨(⟨(σ y).val + d, Nat.lt_of_le_of_lt hd hx_ltN⟩, y), hmem⟩).leftEdge = false ∧
                (cfg.toSixVertexConfig.vtype
                  ⟨(⟨(σ y).val + d, Nat.lt_of_le_of_lt hd hx_ltN⟩, y), hmem⟩).rightEdge =
                  false) := by
          intro d hd
          induction d with
          | zero =>
            intro hmem
            refine ⟨fun _ ↦ ?_, fun h0 ↦ absurd h0 (lt_irrefl 0)⟩
            have hp0 : (⟨(⟨(σ y).val + 0, Nat.lt_of_le_of_lt hd hx_ltN⟩, y), hmem⟩ :
                DiscreteDomain X Y I) = ⟨(σ y, y), hσ_mem⟩ :=
              Subtype.ext (Prod.ext (Fin.ext (Nat.add_zero _)) rfl)
            rw [hp0, hσ_5]; rfl
          | succ d ih =>
            intro hmem
            have hd_prev : (σ y).val + d ≤ x.val := by omega
            have hm_prev : inDiscreteDomain X Y I
                (⟨(σ y).val + d, Nat.lt_of_le_of_lt hd_prev hx_ltN⟩, y) :=
              (inDiscreteDomain_row_iff X Y hI _ y).mpr ⟨by dsimp; omega, by dsimp; omega⟩
            have hr_prev : (cfg.toSixVertexConfig.vtype
                ⟨(⟨(σ y).val + d, Nat.lt_of_le_of_lt hd_prev hx_ltN⟩, y), hm_prev⟩).rightEdge =
                false :=
              if hd0 : d = 0 then (ih hd_prev hm_prev).1 hd0
              else ((ih hd_prev hm_prev).2 (Nat.pos_of_ne_zero hd0)).2
            let p1 : DiscreteDomain X Y I :=
              ⟨(⟨(σ y).val + (d + 1), Nat.lt_of_le_of_lt hd hx_ltN⟩, y), hmem⟩
            have hcomp := cfg.toSixVertexConfig.horiz_compat
              ⟨(⟨(σ y).val + d, Nat.lt_of_le_of_lt hd_prev hx_ltN⟩, y), hm_prev⟩ p1
              (by dsimp [p1]; omega) rfl
            have hl : (cfg.toSixVertexConfig.vtype p1).leftEdge = false := hcomp.symm.trans hr_prev
            have hno6 := cfg.no_type6 p1
            have hr : (cfg.toSixVertexConfig.vtype p1).rightEdge = false := by
              revert hl hno6; cases cfg.toSixVertexConfig.vtype p1 <;> decide
            exact ⟨fun h0 ↦ absurd h0 (Nat.succ_ne_zero d), fun _ ↦ ⟨hl, hr⟩⟩
        have hd_pos : 0 < x.val - (σ y).val := Nat.sub_pos_of_lt hgt_x
        have hsum : (σ y).val + (x.val - (σ y).val) = x.val := Nat.add_sub_of_le hgt_x.le
        have hmem_x : inDiscreteDomain X Y I
            (⟨(σ y).val + (x.val - (σ y).val), hsum.symm ▸ hx_ltN⟩, y) := by
          convert p.2 using 1; exact Prod.ext (Fin.ext hsum) rfl
        obtain ⟨hl, hr⟩ := (hprop (x.val - (σ y).val) hsum.le hmem_x).2 hd_pos
        have hp_eq : (⟨(⟨(σ y).val + (x.val - (σ y).val), hsum.symm ▸ hx_ltN⟩, y), hmem_x⟩ :
            DiscreteDomain X Y I) = p := Subtype.ext (Prod.ext (Fin.ext hsum) rfl)
        rw [hp_eq] at hl hr
        have hgt_v : (σ y).val < x.val := hgt_x
        exact ⟨hl.trans (decide_eq_false (not_le.mpr hgt_x)).symm,
          hr.trans (decide_eq_false (by omega)).symm⟩
  have hBT : (cfg.toSixVertexConfig.vtype p).bottomEdge = decide (σ.symm p.1.1 < p.1.2) ∧
      (cfg.toSixVertexConfig.vtype p).topEdge = decide ((σ.symm p.1.1).val < p.1.2.val + 1) := by
    set x := p.1.1
    set y := p.1.2
    have hy_ltN : y.val < N := y.isLt
    set y0 := σ.symm x
    have hσ_y0 : σ y0 = x := σ.apply_symm_apply x
    obtain ⟨hy0_mem, hy0_5⟩ : ∃ hmem : inDiscreteDomain X Y I (x, y0),
        cfg.toSixVertexConfig.vtype ⟨(x, y0), hmem⟩ = .type5 := by
      obtain ⟨hm, h5⟩ := hrow_spec y0
      have hsub : (⟨(x, y0), hσ_y0 ▸ hm⟩ : DiscreteDomain X Y I) = ⟨(σ y0, y0), hm⟩ :=
        Subtype.ext (Prod.ext hσ_y0.symm rfl)
      exact ⟨hσ_y0 ▸ hm, (congrArg cfg.toSixVertexConfig.vtype hsub).trans h5⟩
    obtain ⟨hlt, hleN⟩ := col_interval_bounds X Y hI x
    set a := Y (colMin I hI (X.blockOf x)).castSucc
    obtain ⟨hy_a, hy_b⟩ := (inDiscreteDomain_col_iff X Y hI x y).mp p.2
    obtain ⟨hy0_a, hy0_b⟩ := (inDiscreteDomain_col_iff X Y hI x y0).mp hy0_mem
    by_cases heq : y = y0
    · have hp_eq : p = ⟨(x, y0), hy0_mem⟩ := Subtype.ext (Prod.ext rfl heq)
      rw [hp_eq, hy0_5, heq]
      simp [SixVertexType.bottomEdge_def, SixVertexType.topEdge_def, SixVertexType.edges_def]
    · rcases lt_or_gt_of_ne heq with hlt_y | hgt_y
      · have hprop : ∀ d : ℕ, (hd : a + d ≤ y.val) →
            ∀ hmem : inDiscreteDomain X Y I (x, ⟨a + d, Nat.lt_of_le_of_lt hd hy_ltN⟩),
              (cfg.toSixVertexConfig.vtype
                ⟨(x, ⟨a + d, Nat.lt_of_le_of_lt hd hy_ltN⟩), hmem⟩).bottomEdge = false ∧
              (cfg.toSixVertexConfig.vtype
                ⟨(x, ⟨a + d, Nat.lt_of_le_of_lt hd hy_ltN⟩), hmem⟩).topEdge = false := by
          intro d hd
          induction d with
          | zero =>
            intro hmem
            let p0 : DiscreteDomain X Y I := ⟨(x, ⟨a + 0, Nat.lt_of_le_of_lt hd hy_ltN⟩), hmem⟩
            have hbot_out : ∀ y' : Fin N, y'.val + 1 = a + 0 →
                ¬ inDiscreteDomain X Y I (x, y') := by
              intro y' _ hm'
              have ha_le := ((inDiscreteDomain_col_iff X Y hI x y').mp hm').1
              change a ≤ y'.val at ha_le; omega
            have hb : (cfg.toSixVertexConfig.vtype p0).bottomEdge = false :=
              cfg.toSixVertexConfig.bottom_bdry p0 hbot_out
            have hne5 : cfg.toSixVertexConfig.vtype p0 ≠ .type5 := fun h5 ↦ by
              have hx_eq := (hrow_uniq x _ hmem).mp h5
              have hy_eq : (⟨a + 0, Nat.lt_of_le_of_lt hd hy_ltN⟩ : Fin N) = y0 :=
                σ.injective (hx_eq.symm.trans hσ_y0.symm)
              have hval := congrArg Fin.val hy_eq
              dsimp at hval; have hlt_v : y.val < y0.val := hlt_y; omega
            have ht : (cfg.toSixVertexConfig.vtype p0).topEdge = false := by
              revert hb hne5; cases cfg.toSixVertexConfig.vtype p0 <;> decide
            exact ⟨hb, ht⟩
          | succ d ih =>
            intro hmem
            have hd_prev : a + d ≤ y.val := by omega
            have hm_prev : inDiscreteDomain X Y I
                (x, ⟨a + d, Nat.lt_of_le_of_lt hd_prev hy_ltN⟩) :=
              (inDiscreteDomain_col_iff X Y hI x _).mpr ⟨by dsimp; omega, by dsimp; omega⟩
            have ht_prev := (ih hd_prev hm_prev).2
            let p1 : DiscreteDomain X Y I :=
              ⟨(x, ⟨a + (d + 1), Nat.lt_of_le_of_lt hd hy_ltN⟩), hmem⟩
            have hcomp := cfg.toSixVertexConfig.vert_compat
              ⟨(x, ⟨a + d, Nat.lt_of_le_of_lt hd_prev hy_ltN⟩), hm_prev⟩ p1
              rfl (by dsimp [p1]; omega)
            have hb : (cfg.toSixVertexConfig.vtype p1).bottomEdge = false :=
              hcomp.symm.trans ht_prev
            have hne5 : cfg.toSixVertexConfig.vtype p1 ≠ .type5 := fun h5 ↦ by
              have hx_eq := (hrow_uniq x _ hmem).mp h5
              have hy_eq : (⟨a + (d + 1), Nat.lt_of_le_of_lt hd hy_ltN⟩ : Fin N) = y0 :=
                σ.injective (hx_eq.symm.trans hσ_y0.symm)
              have hval := congrArg Fin.val hy_eq
              dsimp at hval; have hlt_v : y.val < y0.val := hlt_y; omega
            have ht : (cfg.toSixVertexConfig.vtype p1).topEdge = false := by
              revert hb hne5; cases cfg.toSixVertexConfig.vtype p1 <;> decide
            exact ⟨hb, ht⟩
        have hsum : a + (y.val - a) = y.val := Nat.add_sub_of_le hy_a
        have hmem_y : inDiscreteDomain X Y I (x, ⟨a + (y.val - a), hsum.symm ▸ hy_ltN⟩) := by
          convert p.2 using 1; exact Prod.ext rfl (Fin.ext hsum)
        obtain ⟨hb, ht⟩ := hprop (y.val - a) hsum.le hmem_y
        have hp_eq : (⟨(x, ⟨a + (y.val - a), hsum.symm ▸ hy_ltN⟩), hmem_y⟩ :
            DiscreteDomain X Y I) = p := Subtype.ext (Prod.ext rfl (Fin.ext hsum))
        rw [hp_eq] at hb ht
        have hlt_v : y.val < y0.val := hlt_y
        exact ⟨hb.trans (decide_eq_false (not_lt.mpr hlt_y.le)).symm,
          ht.trans (decide_eq_false (by omega)).symm⟩
      · have hprop : ∀ d : ℕ, (hd : y0.val + d ≤ y.val) →
            ∀ hmem : inDiscreteDomain X Y I (x, ⟨y0.val + d, Nat.lt_of_le_of_lt hd hy_ltN⟩),
              (d = 0 → (cfg.toSixVertexConfig.vtype
                ⟨(x, ⟨y0.val + d, Nat.lt_of_le_of_lt hd hy_ltN⟩), hmem⟩).topEdge = true) ∧
              (0 < d → (cfg.toSixVertexConfig.vtype
                ⟨(x, ⟨y0.val + d, Nat.lt_of_le_of_lt hd hy_ltN⟩), hmem⟩).bottomEdge = true ∧
                (cfg.toSixVertexConfig.vtype
                  ⟨(x, ⟨y0.val + d, Nat.lt_of_le_of_lt hd hy_ltN⟩), hmem⟩).topEdge = true) := by
          intro d hd
          induction d with
          | zero =>
            intro hmem
            refine ⟨fun _ ↦ ?_, fun h0 ↦ absurd h0 (lt_irrefl 0)⟩
            have hp0 : (⟨(x, ⟨y0.val + 0, Nat.lt_of_le_of_lt hd hy_ltN⟩), hmem⟩ :
                DiscreteDomain X Y I) = ⟨(x, y0), hy0_mem⟩ :=
              Subtype.ext (Prod.ext rfl (Fin.ext (Nat.add_zero _)))
            rw [hp0, hy0_5]; rfl
          | succ d ih =>
            intro hmem
            have hd_prev : y0.val + d ≤ y.val := by omega
            have hm_prev : inDiscreteDomain X Y I
                (x, ⟨y0.val + d, Nat.lt_of_le_of_lt hd_prev hy_ltN⟩) :=
              (inDiscreteDomain_col_iff X Y hI x _).mpr ⟨by dsimp; omega, by dsimp; omega⟩
            have ht_prev : (cfg.toSixVertexConfig.vtype
                ⟨(x, ⟨y0.val + d, Nat.lt_of_le_of_lt hd_prev hy_ltN⟩), hm_prev⟩).topEdge = true :=
              if hd0 : d = 0 then (ih hd_prev hm_prev).1 hd0
              else ((ih hd_prev hm_prev).2 (Nat.pos_of_ne_zero hd0)).2
            let p1 : DiscreteDomain X Y I :=
              ⟨(x, ⟨y0.val + (d + 1), Nat.lt_of_le_of_lt hd hy_ltN⟩), hmem⟩
            have hcomp := cfg.toSixVertexConfig.vert_compat
              ⟨(x, ⟨y0.val + d, Nat.lt_of_le_of_lt hd_prev hy_ltN⟩), hm_prev⟩ p1
              rfl (by dsimp [p1]; omega)
            have hb : (cfg.toSixVertexConfig.vtype p1).bottomEdge = true := hcomp.symm.trans ht_prev
            have hno6 := cfg.no_type6 p1
            have ht : (cfg.toSixVertexConfig.vtype p1).topEdge = true := by
              revert hb hno6; cases cfg.toSixVertexConfig.vtype p1 <;> decide
            exact ⟨fun h0 ↦ absurd h0 (Nat.succ_ne_zero d), fun _ ↦ ⟨hb, ht⟩⟩
        have hd_pos : 0 < y.val - y0.val := Nat.sub_pos_of_lt hgt_y
        have hsum : y0.val + (y.val - y0.val) = y.val := Nat.add_sub_of_le hgt_y.le
        have hmem_y : inDiscreteDomain X Y I
            (x, ⟨y0.val + (y.val - y0.val), hsum.symm ▸ hy_ltN⟩) := by
          convert p.2 using 1; exact Prod.ext rfl (Fin.ext hsum)
        obtain ⟨hb, ht⟩ := (hprop (y.val - y0.val) hsum.le hmem_y).2 hd_pos
        have hp_eq : (⟨(x, ⟨y0.val + (y.val - y0.val), hsum.symm ▸ hy_ltN⟩), hmem_y⟩ :
            DiscreteDomain X Y I) = p := Subtype.ext (Prod.ext rfl (Fin.ext hsum))
        rw [hp_eq] at hb ht
        exact ⟨hb.trans (decide_eq_true hgt_y).symm,
          ht.trans (decide_eq_true (Nat.lt_succ_of_le hgt_y.le)).symm⟩
  rw [edges_fullSquareVertexType]
  exact Prod.ext hLR.1 (Prod.ext hLR.2 (Prod.ext hBT.1 hBT.2))

/-- **Bijection of Theorem 2.11 (`Theorem_correspondence`, `6v_perm4.tex:329-331`)**: for any
convex `0/1` array `I`, degenerate six-vertex configurations on `Ω^{X,Y,I}` are in canonical
bijection with permutations `σ` restricted by `Ω^{X,Y,I}`, identifying `.type5` vertices with
`{(σ m, m)}`. -/
def degenerateSixVertexEquivRestrictedPerm {k l N : ℕ} (X : DiscreteGrid k N)
    (Y : DiscreteGrid l N) (I : Matrix (Fin k) (Fin l) Bool) (hI : IsConvexArray I) :
    DegenerateSixVertexConfig X Y I ≃ {σ : Equiv.Perm (Fin N) // IsRestrictedPerm X Y I σ} where
  toFun := permOfDegenerateConfig X Y hI
  invFun := fun ⟨σ, hσ⟩ ↦ degenerateConfigOfRestrictedPerm X Y hI σ hσ
  left_inv := fun cfg ↦ by
    ext p
    exact SixVertexType.edges_injective (edges_eq_of_degenerateConfig X Y hI cfg p).symm
  right_inv := fun ⟨σ, hσ⟩ ↦ Subtype.ext (Equiv.ext fun y ↦ by
    let d := degenerateConfigOfRestrictedPerm X Y hI σ hσ
    exact (d.existsUnique_type5_in_row hI y).unique
      (d.existsUnique_type5_in_row hI y).choose_spec.1
      ⟨hσ y, (fullSquareVertexType_ne_type6_and_eq_type5_iff σ (σ y, y)).2.mpr rfl⟩)

/-- Definitional inverse unfolding of `degenerateSixVertexEquivRestrictedPerm`. -/
theorem degenerateSixVertexEquivRestrictedPerm_symm_def {k l N : ℕ} (X : DiscreteGrid k N)
    (Y : DiscreteGrid l N) (I : Matrix (Fin k) (Fin l) Bool) (hI : IsConvexArray I)
    (σ : {σ : Equiv.Perm (Fin N) // IsRestrictedPerm X Y I σ}) :
    (degenerateSixVertexEquivRestrictedPerm X Y I hI).symm σ =
      degenerateConfigOfRestrictedPerm X Y hI σ.1 σ.2 := rfl

/-- Under `degenerateSixVertexEquivRestrictedPerm`, a vertex `p ∈ Ω^{X,Y,I}` has `.type5` iff
`p.1 = σ p.2`. -/
theorem vtype_eq_type5_iff_apply {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) (hI : IsConvexArray I)
    (cfg : DegenerateSixVertexConfig X Y I) (p : DiscreteDomain X Y I) :
    cfg.toSixVertexConfig.vtype p = .type5 ↔
      p.1.1 = (degenerateSixVertexEquivRestrictedPerm X Y I hI cfg).1 p.1.2 := by
  conv_lhs => rw [← (degenerateSixVertexEquivRestrictedPerm X Y I hI).left_inv cfg]
  exact (fullSquareVertexType_ne_type6_and_eq_type5_iff _ p.1).2

/-! ### 2. Weight Correspondence and `Theorem_correspondence` -/

private lemma prod_fullSquare_degenerateVertexWeight {N : ℕ} (σ : Equiv.Perm (Fin N))
    {a b : ℝ} (ha : a ≠ 0) :
    (∏ p : Fin N × Fin N, degenerateVertexWeight a b (fullSquareVertexType σ p)) =
      (a ^ 2) ^ N.choose 2 * mallowsWeight (b ^ 2 / a ^ 2) σ := by
  let e : Fin N × Fin N ≃ Fin N × Fin N := Equiv.prodCongr σ (Equiv.refl (Fin N))
  rw [← e.prod_comp]
  let g : Fin N → Fin N → ℝ := fun i y ↦
    degenerateVertexWeight a b (fullSquareVertexType σ (σ i, y))
  change (∏ p : Fin N × Fin N, g p.1 p.2) = _
  have hg_diag : ∀ i : Fin N, g i i = 1 := fun i ↦ by
    simp [g, fullSquareVertexType, degenerateVertexWeight_def]
  have hg_pair : ∀ (i y : Fin N), i < y →
      g i y * g y i = a ^ 2 * (if σ y < σ i then b ^ 2 / a ^ 2 else 1) := fun i y hlt ↦ by
    have hne_i : σ i ≠ σ y := fun h ↦ hlt.ne (σ.injective h)
    have hne_y : σ y ≠ σ i := hne_i.symm
    by_cases hinv : σ y < σ i
    · have ht1 : fullSquareVertexType σ (σ i, y) = .type4 := by
        rw [fullSquareVertexType_def]; simp [hne_i, hinv, hinv.not_gt, hlt.not_gt]
      have ht2 : fullSquareVertexType σ (σ y, i) = .type3 := by
        rw [fullSquareVertexType_def]; simp [hne_y, hinv, hinv.not_gt, hlt.not_gt]
      simp only [hinv, ↓reduceIte]; dsimp [g]; rw [ht1, ht2]
      simp only [degenerateVertexWeight_def]; field_simp [ha]
    · have hgt : σ i < σ y := lt_of_le_of_ne (le_of_not_gt hinv) hne_i
      have ht1 : fullSquareVertexType σ (σ i, y) = .type2 := by
        rw [fullSquareVertexType_def]; simp [hne_i, hgt, hgt.not_gt, hlt]
      have ht2 : fullSquareVertexType σ (σ y, i) = .type1 := by
        rw [fullSquareVertexType_def]; simp [hne_y, hgt, hlt]
      simp only [hinv, ↓reduceIte]; dsimp [g]; rw [ht1, ht2]
      simp only [degenerateVertexWeight_def]; ring
  set U := Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2
  set L := Finset.univ.filter fun p : Fin N × Fin N ↦ p.2 < p.1
  set D := Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 = p.2
  have hpart1 : (Finset.univ : Finset (Fin N × Fin N)) = D ∪ (U ∪ L) := by
    ext ⟨i, y⟩
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, D, U, L]
    rcases lt_trichotomy i y with h | h | h <;> simp [h]
  have hdisj_UL : Disjoint U L := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hdisj_D : Disjoint D (U ∪ L) := by
    rw [Finset.disjoint_union_right]
    exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.ne h1,
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.ne' h1⟩
  rw [hpart1, Finset.prod_union hdisj_D, Finset.prod_union hdisj_UL]
  have hprod_D : (∏ p ∈ D, g p.1 p.2) = 1 :=
    Finset.prod_eq_one fun p hp ↦ (Finset.mem_filter.mp hp).2 ▸ hg_diag p.1
  have hprod_L : (∏ p ∈ L, g p.1 p.2) = ∏ p ∈ U, g p.2 p.1 :=
    Finset.prod_bij (fun p _ ↦ p.swap)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨p.swap,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, Prod.swap_swap p⟩)
      (fun _ _ ↦ rfl)
  rw [hprod_D, one_mul, hprod_L, ← Finset.prod_mul_distrib,
    Finset.prod_congr rfl (fun p hp ↦ hg_pair p.1 p.2 (Finset.mem_filter.mp hp).2),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const]
  have hcard_U : U.card = N.choose 2 := by
    dsimp [U]; rw [Fintype.card_product_filter_lt, Fintype.card_fin]
  have hcard_inv : (U.filter fun p ↦ σ p.2 < σ p.1).card = permInversions σ := by
    rw [permInversions_def, Finset.inversions_univ]
    congr 1; ext p; simp [U]
  rw [hcard_U]
  dsimp [U] at hcard_inv ⊢
  rw [hcard_inv, mallowsWeight_def]

/-- Deterministic vertex type placed at any `p ∉ Ω^{X,Y,I}` when extending a configuration on a
convex domain `Ω^{X,Y,I}` to the full `N × N` square with Domain Wall Boundary Conditions
(`6v_perm4.tex:338`). -/
def outsideCornerVertexType {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) (hI : IsConvexArray I) (p : Fin N × Fin N) : SixVertexType :=
  if X.blockOf p.1 < rowMin I hI (Y.blockOf p.2) then
    if colMax I hI (X.blockOf p.1) < Y.blockOf p.2 then .type2 else .type3
  else
    if colMax I hI (X.blockOf p.1) < Y.blockOf p.2 then .type4 else .type1

/-- Definitional unfolding of `outsideCornerVertexType`. -/
theorem outsideCornerVertexType_def {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) (hI : IsConvexArray I) (p : Fin N × Fin N) :
    outsideCornerVertexType X Y I hI p =
      if X.blockOf p.1 < rowMin I hI (Y.blockOf p.2) then
        if colMax I hI (X.blockOf p.1) < Y.blockOf p.2 then .type2 else .type3
      else
        if colMax I hI (X.blockOf p.1) < Y.blockOf p.2 then .type4 else .type1 := rfl

private lemma fullSquareVertexType_eq_outside {k l N : ℕ} (X : DiscreteGrid k N)
    (Y : DiscreteGrid l N) {I : Matrix (Fin k) (Fin l) Bool} (hI : IsConvexArray I)
    {σ : Equiv.Perm (Fin N)} (hσ : IsRestrictedPerm X Y I σ) {p : Fin N × Fin N}
    (hp : ¬ inDiscreteDomain X Y I p) :
    fullSquareVertexType σ p = outsideCornerVertexType X Y I hI p := by
  let u := X.blockOf p.1
  let v := Y.blockOf p.2
  have hIfalse : I u v = false := by
    rw [inDiscreteDomain_iff_blockOf] at hp; exact Bool.eq_false_iff.mpr hp
  have hu_or : u < rowMin I hI v ∨ rowMax I hI v < u := by
    by_contra hnot; push Not at hnot
    exact Bool.false_ne_true (hIfalse ▸
      (apply_eq_true_iff_rowMin_le_and_le_rowMax I hI u v).mpr ⟨hnot.1, hnot.2⟩)
  have hv_or : v < colMin I hI u ∨ colMax I hI u < v := by
    by_contra hnot; push Not at hnot
    exact Bool.false_ne_true (hIfalse ▸
      (apply_eq_true_iff_colMin_le_and_le_colMax I hI u v).mpr ⟨hnot.1, hnot.2⟩)
  obtain ⟨hσy1, hσy2⟩ := (inDiscreteDomain_row_iff X Y hI (σ p.2) p.2).mp (hσ p.2)
  have hmem_symm : inDiscreteDomain X Y I (p.1, σ.symm p.1) := by simpa using hσ (σ.symm p.1)
  obtain ⟨hσx1, hσx2⟩ := (inDiscreteDomain_col_iff X Y hI p.1 (σ.symm p.1)).mp hmem_symm
  obtain ⟨hx1, hx2⟩ := X.mem_blockOf p.1
  obtain ⟨hy1, hy2⟩ := Y.mem_blockOf p.2
  rw [fullSquareVertexType_def, outsideCornerVertexType_def]
  rcases hu_or with hu_lt | hu_gt <;> rcases hv_or with hv_lt | hv_gt
  · have hpx : p.1 < σ p.2 := Fin.lt_def.mpr (lt_of_lt_of_le hx2
      ((X.monotone (Fin.succ_le_castSucc_iff.mpr hu_lt)).trans hσy1))
    have hpy : p.2 < σ.symm p.1 := Fin.lt_def.mpr (lt_of_lt_of_le hy2
      ((Y.monotone (Fin.succ_le_castSucc_iff.mpr hv_lt)).trans hσx1))
    simp [u, v, hu_lt, hpx, hpx.ne, hpx.not_gt, hpy.not_gt,
      not_lt.mpr (hv_lt.le.trans (colMin_le_colMax I hI u))]
  · have hpx : p.1 < σ p.2 := Fin.lt_def.mpr (lt_of_lt_of_le hx2
      ((X.monotone (Fin.succ_le_castSucc_iff.mpr hu_lt)).trans hσy1))
    have hpy : σ.symm p.1 < p.2 := Fin.lt_def.mpr (lt_of_lt_of_le hσx2
      ((Y.monotone (Fin.succ_le_castSucc_iff.mpr hv_gt)).trans hy1))
    simp [u, v, hu_lt, hv_gt, hpx, hpx.ne, hpx.not_gt, hpy]
  · have hpx : σ p.2 < p.1 := Fin.lt_def.mpr (lt_of_lt_of_le hσy2
      ((X.monotone (Fin.succ_le_castSucc_iff.mpr hu_gt)).trans hx1))
    have hpy : p.2 < σ.symm p.1 := Fin.lt_def.mpr (lt_of_lt_of_le hy2
      ((Y.monotone (Fin.succ_le_castSucc_iff.mpr hv_lt)).trans hσx1))
    have hnot_u : ¬ u < rowMin I hI v :=
      not_lt.mpr ((rowMin_le_rowMax I hI v).trans hu_gt.le)
    have hnot_v : ¬ colMax I hI u < v :=
      not_lt.mpr (hv_lt.le.trans (colMin_le_colMax I hI u))
    simp [u, v, hnot_u, hnot_v, hpx, hpx.ne', hpy]
  · have hpx : σ p.2 < p.1 := Fin.lt_def.mpr (lt_of_lt_of_le hσy2
      ((X.monotone (Fin.succ_le_castSucc_iff.mpr hu_gt)).trans hx1))
    have hpy : σ.symm p.1 < p.2 := Fin.lt_def.mpr (lt_of_lt_of_le hσx2
      ((Y.monotone (Fin.succ_le_castSucc_iff.mpr hv_gt)).trans hy1))
    have hnot_u : ¬ u < rowMin I hI v :=
      not_lt.mpr ((rowMin_le_rowMax I hI v).trans hu_gt.le)
    simp [u, v, hnot_u, hv_gt, hpx, hpx.ne', hpx.not_gt, hpy.not_gt]

/-- Product of vertex weights outside `Ω^{X,Y,I}` (`σ`-independent prefactor in Theorem 2.11). -/
def outsideCornerWeight {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) (hI : IsConvexArray I) (a b : ℝ) : ℝ :=
  ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ ¬ inDiscreteDomain X Y I p),
    degenerateVertexWeight a b (outsideCornerVertexType X Y I hI p)

/-- Definitional unfolding of `outsideCornerWeight`. -/
theorem outsideCornerWeight_def {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) (hI : IsConvexArray I) (a b : ℝ) :
    outsideCornerWeight X Y I hI a b =
      ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ ¬ inDiscreteDomain X Y I p),
        degenerateVertexWeight a b (outsideCornerVertexType X Y I hI p) := rfl

/-- `outsideCornerWeight` is strictly positive whenever `a > 0` and `b > 0`. -/
theorem outsideCornerWeight_pos {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) (hI : IsConvexArray I) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < outsideCornerWeight X Y I hI a b := by
  refine Finset.prod_pos fun p _ ↦ ?_
  rw [outsideCornerVertexType_def]
  split_ifs <;> simp [degenerateVertexWeight_def, ha, hb]

/-- Exact weight proportionality between `degenerateSixVertexWeight` and `mallowsWeight (b^2 / a^2)`
(`6v_perm4.tex:352-355`). -/
theorem degenerateSixVertexWeight_eq_const_mul_mallowsWeight {k l N : ℕ} (X : DiscreteGrid k N)
    (Y : DiscreteGrid l N) (I : Matrix (Fin k) (Fin l) Bool) (hI : IsConvexArray I)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (cfg : DegenerateSixVertexConfig X Y I) :
    degenerateSixVertexWeight a b cfg =
      ((a ^ 2) ^ N.choose 2 / outsideCornerWeight X Y I hI a b) *
        mallowsWeight (b ^ 2 / a ^ 2) (degenerateSixVertexEquivRestrictedPerm X Y I hI cfg).1 := by
  let σ := (degenerateSixVertexEquivRestrictedPerm X Y I hI cfg).1
  have hσ := (degenerateSixVertexEquivRestrictedPerm X Y I hI cfg).2
  have hcfg : cfg = degenerateConfigOfRestrictedPerm X Y hI σ hσ :=
    ((degenerateSixVertexEquivRestrictedPerm X Y I hI).left_inv cfg).symm
  have hout_ne : outsideCornerWeight X Y I hI a b ≠ 0 :=
    (outsideCornerWeight_pos X Y I hI ha hb).ne'
  have hdom : degenerateSixVertexWeight a b cfg =
      ∏ p ∈ Finset.univ.filter (inDiscreteDomain X Y I),
        degenerateVertexWeight a b (fullSquareVertexType σ p) := by
    rw [hcfg, degenerateSixVertexWeight_def, sixVertexWeight_eq_prod_domain]
    refine Finset.prod_bij (fun p _ ↦ p.1)
      (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hout : outsideCornerWeight X Y I hI a b =
      ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ ¬ inDiscreteDomain X Y I p),
        degenerateVertexWeight a b (fullSquareVertexType σ p) := by
    rw [outsideCornerWeight_def]
    exact Finset.prod_congr rfl fun p hp ↦
      congrArg (degenerateVertexWeight a b)
        (fullSquareVertexType_eq_outside X Y hI hσ (Finset.mem_filter.mp hp).2).symm
  have hmul : degenerateSixVertexWeight a b cfg * outsideCornerWeight X Y I hI a b =
      (a ^ 2) ^ N.choose 2 * mallowsWeight (b ^ 2 / a ^ 2) σ := by
    rw [hdom, hout, Finset.prod_filter_mul_prod_filter_not,
      prod_fullSquare_degenerateVertexWeight σ ha.ne']
  rw [div_mul_eq_mul_div, eq_div_iff hout_ne]
  exact hmul

/-- **Theorem 2.11 (`Theorem_correspondence`, `6v_perm4.tex:329-331`)**: for any convex array `I`
with at least one restricted permutation and any weights `a, b > 0`, the degenerate six-vertex
partition function is strictly positive and `degenerateSixVertexEquivRestrictedPerm` pushes
`degenerateSixVertexProb X Y I a b` identically onto `mallowsProb X Y I (b^2 / a^2)`. -/
theorem theorem_correspondence {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) (hI : IsConvexArray I)
    (hne : (restrictedPermFinset X Y I).Nonempty) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (S : Set (Equiv.Perm (Fin N))) :
    0 < degenerateSixVertexPartitionFun X Y I a b ∧
      degenerateSixVertexProb X Y I a b
        {cfg | (degenerateSixVertexEquivRestrictedPerm X Y I hI cfg).1 ∈ S} =
        mallowsProb X Y I (b ^ 2 / a ^ 2) S := by
  let e := degenerateSixVertexEquivRestrictedPerm X Y I hI
  let C := (a ^ 2) ^ N.choose 2 / outsideCornerWeight X Y I hI a b
  have hC_pos : 0 < C := div_pos (pow_pos (sq_pos_of_pos ha) _)
    (outsideCornerWeight_pos X Y I hI ha hb)
  have hC_ne : C ≠ 0 := hC_pos.ne'
  have hsum_sub : ∀ f : Equiv.Perm (Fin N) → ℝ,
      (∑ σ : {σ : Equiv.Perm (Fin N) // IsRestrictedPerm X Y I σ}, f σ.1) =
        ∑ σ ∈ restrictedPermFinset X Y I, f σ := fun f ↦ by
    refine Finset.sum_bij (fun σ _ ↦ σ.1) (fun σ _ ↦ mem_restrictedPermFinset.mpr σ.2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun σ hσ ↦ ⟨⟨σ, mem_restrictedPermFinset.mp hσ⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hZ : degenerateSixVertexPartitionFun X Y I a b =
      C * mallowsPartitionFun X Y I (b ^ 2 / a ^ 2) := by
    rw [degenerateSixVertexPartitionFun_def]
    simp_rw [degenerateSixVertexWeight_eq_const_mul_mallowsWeight X Y I hI ha hb]
    change (∑ cfg, C * mallowsWeight (b ^ 2 / a ^ 2) (e cfg).1) = _
    rw [e.sum_comp (fun σ ↦ C * mallowsWeight (b ^ 2 / a ^ 2) σ.1),
      ← Finset.mul_sum, hsum_sub, mallowsPartitionFun_def]
  have hnum : (∑ cfg : DegenerateSixVertexConfig X Y I,
      {cfg | (e cfg).1 ∈ S}.indicator (degenerateSixVertexWeight a b) cfg) =
      C * ∑ σ ∈ restrictedPermFinset X Y I, S.indicator (mallowsWeight (b ^ 2 / a ^ 2)) σ := by
    have hind : ∀ cfg : DegenerateSixVertexConfig X Y I,
        {cfg | (e cfg).1 ∈ S}.indicator (degenerateSixVertexWeight a b) cfg =
          C * S.indicator (mallowsWeight (b ^ 2 / a ^ 2)) (e cfg).1 := fun cfg ↦ by
      by_cases hS : (e cfg).1 ∈ S
      · simp [hS, degenerateSixVertexWeight_eq_const_mul_mallowsWeight X Y I hI ha hb cfg, C, e]
      · simp [hS]
    simp_rw [hind]
    rw [e.sum_comp (fun σ ↦ C * S.indicator (mallowsWeight (b ^ 2 / a ^ 2)) σ.1),
      ← Finset.mul_sum, hsum_sub]
  refine ⟨?_, ?_⟩
  · rw [hZ]
    exact mul_pos hC_pos
      (mallowsPartitionFun_pos hne (div_pos (sq_pos_of_pos hb) (sq_pos_of_pos ha)))
  · rw [degenerateSixVertexProb_def, hnum, hZ, mallowsProb_def, mul_div_mul_left _ _ hC_ne]

/-! ### 3. Six-Vertex Height Function and `Proposition_Height_to_Permuton` -/

/-- Canonical extension of any `SixVertexConfig X Y I` on a convex domain `Ω^{X,Y,I}` to the full
`N × N` square by placing `outsideCornerVertexType` outside `Ω^{X,Y,I}` (`6v_perm4.tex:338`). -/
def SixVertexConfig.extendFullSquare {k l N : ℕ} {X : DiscreteGrid k N} {Y : DiscreteGrid l N}
    {I : Matrix (Fin k) (Fin l) Bool} (cfg : SixVertexConfig X Y I) (hI : IsConvexArray I)
    (p : Fin N × Fin N) : SixVertexType :=
  if hp : inDiscreteDomain X Y I p then cfg.vtype ⟨p, hp⟩
  else outsideCornerVertexType X Y I hI p

/-- Definitional unfolding of `SixVertexConfig.extendFullSquare`. -/
theorem SixVertexConfig.extendFullSquare_def {k l N : ℕ} {X : DiscreteGrid k N}
    {Y : DiscreteGrid l N} {I : Matrix (Fin k) (Fin l) Bool} (cfg : SixVertexConfig X Y I)
    (hI : IsConvexArray I) (p : Fin N × Fin N) :
    cfg.extendFullSquare hI p =
      if hp : inDiscreteDomain X Y I p then cfg.vtype ⟨p, hp⟩
      else outsideCornerVertexType X Y I hI p := rfl

private lemma outsideCorner_leftEdge {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) (hI : IsConvexArray I) (p : Fin N × Fin N) :
    (outsideCornerVertexType X Y I hI p).leftEdge =
      decide (X.blockOf p.1 < rowMin I hI (Y.blockOf p.2)) := by
  rw [outsideCornerVertexType_def]
  split_ifs <;> simp [SixVertexType.leftEdge_def, SixVertexType.edges_def, *]

private lemma outsideCorner_rightEdge {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) (hI : IsConvexArray I) (p : Fin N × Fin N) :
    (outsideCornerVertexType X Y I hI p).rightEdge =
      decide (X.blockOf p.1 < rowMin I hI (Y.blockOf p.2)) := by
  rw [outsideCornerVertexType_def]
  split_ifs <;> simp [SixVertexType.rightEdge_def, SixVertexType.edges_def, *]

private lemma outsideCorner_bottomEdge {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) (hI : IsConvexArray I) (p : Fin N × Fin N) :
    (outsideCornerVertexType X Y I hI p).bottomEdge =
      decide (colMax I hI (X.blockOf p.1) < Y.blockOf p.2) := by
  rw [outsideCornerVertexType_def]
  split_ifs <;> simp [SixVertexType.bottomEdge_def, SixVertexType.edges_def, *]

private lemma outsideCorner_topEdge {k l N : ℕ} (X : DiscreteGrid k N) (Y : DiscreteGrid l N)
    (I : Matrix (Fin k) (Fin l) Bool) (hI : IsConvexArray I) (p : Fin N × Fin N) :
    (outsideCornerVertexType X Y I hI p).topEdge =
      decide (colMax I hI (X.blockOf p.1) < Y.blockOf p.2) := by
  rw [outsideCornerVertexType_def]
  split_ifs <;> simp [SixVertexType.topEdge_def, SixVertexType.edges_def, *]

/-- Horizontal edge compatibility of `SixVertexConfig.extendFullSquare` across all of
`Fin N × Fin N`. -/
theorem SixVertexConfig.extendFullSquare_horiz_compat {k l N : ℕ} {X : DiscreteGrid k N}
    {Y : DiscreteGrid l N} {I : Matrix (Fin k) (Fin l) Bool} (cfg : SixVertexConfig X Y I)
    (hI : IsConvexArray I) (x₁ x₂ y : Fin N) (hx : x₁.val + 1 = x₂.val) :
    (cfg.extendFullSquare hI (x₁, y)).rightEdge =
      (cfg.extendFullSquare hI (x₂, y)).leftEdge := by
  rw [extendFullSquare_def, extendFullSquare_def]
  split_ifs with h1 h2 h2
  · exact cfg.horiz_compat ⟨(x₁, y), h1⟩ ⟨(x₂, y), h2⟩ hx rfl
  · have hright_out : ∀ x' : Fin N, x₁.val + 1 = x'.val → ¬ inDiscreteDomain X Y I (x', y) := by
      intro x' hx'; have heq : x' = x₂ := Fin.ext (hx'.symm.trans hx); rwa [heq]
    rw [cfg.right_bdry ⟨(x₁, y), h1⟩ hright_out, outsideCorner_leftEdge, eq_comm,
      decide_eq_false_iff_not, not_lt]
    obtain ⟨ha1, _⟩ := (inDiscreteDomain_row_iff X Y hI x₁ y).mp h1
    obtain ⟨_, hbx2⟩ := X.mem_blockOf x₂
    by_contra hlt
    have hle : X (X.blockOf x₂).succ ≤ X (rowMin I hI (Y.blockOf y)).castSucc :=
      X.monotone (Fin.succ_le_castSucc_iff.mpr (lt_of_not_ge hlt))
    omega
  · have hleft_out : ∀ x' : Fin N, x'.val + 1 = x₂.val → ¬ inDiscreteDomain X Y I (x', y) := by
      intro x' hx'; have heq : x' = x₁ := Fin.ext (by omega); rwa [heq]
    have hl_true : (cfg.vtype ⟨(x₂, y), h2⟩).leftEdge = true :=
      (cfg.left_bdry ⟨(x₂, y), h2⟩ hleft_out).mpr fun x' hx' ↦ by
        obtain ⟨hax', _⟩ := (inDiscreteDomain_row_iff X Y hI x' y).mp hx'
        by_contra hlt; push Not at hlt
        have hx'lt : x'.val < x₂.val := hlt
        exact h1 ((inDiscreteDomain_row_iff X Y hI x₁ y).mpr ⟨by omega,
          (by omega : x₁.val < x₂.val).trans ((inDiscreteDomain_row_iff X Y hI x₂ y).mp h2).2⟩)
    rw [hl_true, outsideCorner_rightEdge, decide_eq_true_eq]
    rw [inDiscreteDomain_row_iff X Y hI] at h1
    have hx1_lt : x₁.val < X (rowMin I hI (Y.blockOf y)).castSucc := by
      by_contra hge
      exact h1 ⟨Nat.le_of_not_lt hge, (by omega : x₁.val < x₂.val).trans
        ((inDiscreteDomain_row_iff X Y hI x₂ y).mp h2).2⟩
    obtain ⟨hbx1, _⟩ := X.mem_blockOf x₁
    by_contra hge
    have hle : X (rowMin I hI (Y.blockOf y)).castSucc ≤ X (X.blockOf x₁).castSucc :=
      X.monotone (Fin.castSucc_le_castSucc_iff.mpr (le_of_not_gt hge))
    omega
  · rw [outsideCorner_rightEdge, outsideCorner_leftEdge]
    congr 1; refine propext ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
    · by_contra hge
      have hmin_le : rowMin I hI (Y.blockOf y) ≤ X.blockOf x₂ := le_of_not_gt hge
      obtain ⟨_, hbx1⟩ := X.mem_blockOf x₁
      obtain ⟨hbx2, _⟩ := X.mem_blockOf x₂
      have h1_le : X (X.blockOf x₁).succ ≤ X (rowMin I hI (Y.blockOf y)).castSucc :=
        X.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
      have h2_le : X (rowMin I hI (Y.blockOf y)).castSucc ≤ X (X.blockOf x₂).castSucc :=
        X.monotone (Fin.castSucc_le_castSucc_iff.mpr hmin_le)
      have hmin_eq : x₂.val = X (rowMin I hI (Y.blockOf y)).castSucc := by omega
      exact h2 ((inDiscreteDomain_row_iff X Y hI x₂ y).mpr ⟨by omega,
        hmin_eq ▸ (row_interval_bounds X Y hI y).1⟩)
    · refine lt_of_le_of_lt ?_ hlt
      by_contra hgt
      obtain ⟨hbx1, _⟩ := X.mem_blockOf x₁
      obtain ⟨_, hbx2⟩ := X.mem_blockOf x₂
      have hle : X (X.blockOf x₂).succ ≤ X (X.blockOf x₁).castSucc :=
        X.monotone (Fin.succ_le_castSucc_iff.mpr (lt_of_not_ge hgt))
      omega

/-- Vertical edge compatibility of `SixVertexConfig.extendFullSquare` across all of
`Fin N × Fin N`. -/
theorem SixVertexConfig.extendFullSquare_vert_compat {k l N : ℕ} {X : DiscreteGrid k N}
    {Y : DiscreteGrid l N} {I : Matrix (Fin k) (Fin l) Bool} (cfg : SixVertexConfig X Y I)
    (hI : IsConvexArray I) (x y₁ y₂ : Fin N) (hy : y₁.val + 1 = y₂.val) :
    (cfg.extendFullSquare hI (x, y₁)).topEdge =
      (cfg.extendFullSquare hI (x, y₂)).bottomEdge := by
  rw [extendFullSquare_def, extendFullSquare_def]
  split_ifs with h1 h2 h2
  · exact cfg.vert_compat ⟨(x, y₁), h1⟩ ⟨(x, y₂), h2⟩ rfl hy
  · have htop_out : ∀ y' : Fin N, y₁.val + 1 = y'.val → ¬ inDiscreteDomain X Y I (x, y') := by
      intro y' hy'; have heq : y' = y₂ := Fin.ext (hy'.symm.trans hy); rwa [heq]
    have ht_true : (cfg.vtype ⟨(x, y₁), h1⟩).topEdge = true :=
      (cfg.top_bdry ⟨(x, y₁), h1⟩ htop_out).mpr fun y' hy' ↦ by
        by_contra hgt; push Not at hgt
        have hy'gt : y₁.val < y'.val := hgt
        exact h2 ((inDiscreteDomain_col_iff X Y hI x y₂).mpr
          ⟨((inDiscreteDomain_col_iff X Y hI x y₁).mp h1).1.trans (by omega),
           lt_of_le_of_lt (by omega : y₂.val ≤ y'.val)
             ((inDiscreteDomain_col_iff X Y hI x y').mp hy').2⟩)
    rw [ht_true, outsideCorner_bottomEdge, eq_comm, decide_eq_true_eq]
    rw [inDiscreteDomain_col_iff X Y hI] at h2
    obtain ⟨ha1, _⟩ := (inDiscreteDomain_col_iff X Y hI x y₁).mp h1
    have hy2_ge : Y (colMax I hI (X.blockOf x)).succ ≤ y₂.val := by
      by_contra hlt
      exact h2 ⟨ha1.trans (by omega), Nat.lt_of_not_le hlt⟩
    obtain ⟨_, hby2⟩ := Y.mem_blockOf y₂
    by_contra hle
    have hm : Y (Y.blockOf y₂).succ ≤ Y (colMax I hI (X.blockOf x)).succ :=
      Y.monotone (Fin.succ_le_succ_iff.mpr (le_of_not_gt hle))
    omega
  · have hbot_out : ∀ y' : Fin N, y'.val + 1 = y₂.val → ¬ inDiscreteDomain X Y I (x, y') := by
      intro y' hy'; have heq : y' = y₁ := Fin.ext (by omega); rwa [heq]
    rw [cfg.bottom_bdry ⟨(x, y₂), h2⟩ hbot_out, outsideCorner_topEdge, decide_eq_false_iff_not,
      not_lt]
    obtain ⟨_, hb2⟩ := (inDiscreteDomain_col_iff X Y hI x y₂).mp h2
    obtain ⟨hby1, _⟩ := Y.mem_blockOf y₁
    by_contra hlt
    have hm : Y (colMax I hI (X.blockOf x)).succ ≤ Y (Y.blockOf y₁).castSucc :=
      Y.monotone (Fin.succ_le_castSucc_iff.mpr (lt_of_not_ge hlt))
    omega
  · rw [outsideCorner_topEdge, outsideCorner_bottomEdge]
    congr 1; refine propext ⟨fun hlt ↦ lt_of_lt_of_le hlt ?_, fun hlt ↦ ?_⟩
    · by_contra hgt
      obtain ⟨hby1, _⟩ := Y.mem_blockOf y₁
      obtain ⟨_, hby2⟩ := Y.mem_blockOf y₂
      have hm : Y (Y.blockOf y₂).succ ≤ Y (Y.blockOf y₁).castSucc :=
        Y.monotone (Fin.succ_le_castSucc_iff.mpr (lt_of_not_ge hgt))
      omega
    · by_contra hge
      have hle_max : Y.blockOf y₁ ≤ colMax I hI (X.blockOf x) := le_of_not_gt hge
      obtain ⟨_, hby1⟩ := Y.mem_blockOf y₁
      obtain ⟨hby2, _⟩ := Y.mem_blockOf y₂
      have h1_le : Y (Y.blockOf y₁).succ ≤ Y (colMax I hI (X.blockOf x)).succ :=
        Y.monotone (Fin.succ_le_succ_iff.mpr hle_max)
      have h2_le : Y (colMax I hI (X.blockOf x)).succ ≤ Y (Y.blockOf y₂).castSucc :=
        Y.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
      have hlt_b := (col_interval_bounds X Y hI x).1
      exact h1 ((inDiscreteDomain_col_iff X Y hI x y₁).mpr ⟨by omega, by omega⟩)

private lemma extendFullSquare_walls {k l N : ℕ} {X : DiscreteGrid k N} {Y : DiscreteGrid l N}
    {I : Matrix (Fin k) (Fin l) Bool} (cfg : SixVertexConfig X Y I) (hI : IsConvexArray I) :
    (∀ x y : Fin N, x.val = 0 → (cfg.extendFullSquare hI (x, y)).leftEdge = true) ∧
    (∀ x y : Fin N, x.val + 1 = N → (cfg.extendFullSquare hI (x, y)).rightEdge = false) ∧
    (∀ x y : Fin N, y.val = 0 → (cfg.extendFullSquare hI (x, y)).bottomEdge = false) ∧
    (∀ x y : Fin N, y.val + 1 = N → (cfg.extendFullSquare hI (x, y)).topEdge = true) := by
  refine ⟨fun x y hx0 ↦ ?_, fun x y hxN ↦ ?_, fun x y hy0 ↦ ?_, fun x y hyN ↦ ?_⟩
  · rw [SixVertexConfig.extendFullSquare_def]
    split_ifs with hm
    · exact (cfg.left_bdry ⟨(x, y), hm⟩ (fun x' hx' ↦ by dsimp at hx'; omega)).mpr
        fun x' _ ↦ Fin.le_def.mpr (by dsimp; omega)
    · rw [outsideCorner_leftEdge, decide_eq_true_eq]
      rw [inDiscreteDomain_row_iff X Y hI] at hm
      have hlt_b := (row_interval_bounds X Y hI y).1
      have hpos : 0 < X (rowMin I hI (Y.blockOf y)).castSucc := by
        by_contra h0; exact hm ⟨by omega, by omega⟩
      obtain ⟨hbx, _⟩ := X.mem_blockOf x
      by_contra hge
      have hle : X (rowMin I hI (Y.blockOf y)).castSucc ≤ X (X.blockOf x).castSucc :=
        X.monotone (Fin.castSucc_le_castSucc_iff.mpr (le_of_not_gt hge))
      omega
  · rw [SixVertexConfig.extendFullSquare_def]
    split_ifs with hm
    · exact cfg.right_bdry ⟨(x, y), hm⟩ fun x' hx' ↦ absurd x'.isLt (by dsimp at hx'; omega)
    · rw [outsideCorner_rightEdge, decide_eq_false_iff_not, not_lt]
      rw [inDiscreteDomain_row_iff X Y hI] at hm
      obtain ⟨hlt_b, _⟩ := row_interval_bounds X Y hI y
      have hge : X (rowMax I hI (Y.blockOf y)).succ ≤ x.val := by
        by_contra hlt; exact hm ⟨by omega, Nat.lt_of_not_le hlt⟩
      obtain ⟨_, hbx⟩ := X.mem_blockOf x
      refine (rowMin_le_rowMax I hI (Y.blockOf y)).trans ?_
      by_contra hlt
      have hle : X (X.blockOf x).succ ≤ X (rowMax I hI (Y.blockOf y)).succ :=
        X.monotone (Fin.succ_le_succ_iff.mpr (lt_of_not_ge hlt).le)
      omega
  · rw [SixVertexConfig.extendFullSquare_def]
    split_ifs with hm
    · exact cfg.bottom_bdry ⟨(x, y), hm⟩ fun y' hy' ↦ by dsimp at hy'; omega
    · rw [outsideCorner_bottomEdge, decide_eq_false_iff_not, not_lt]
      obtain ⟨hby0, _⟩ := Y.mem_blockOf y
      by_contra hlt
      have hm_le : Y (colMax I hI (X.blockOf x)).succ ≤ Y (Y.blockOf y).castSucc :=
        Y.monotone (Fin.succ_le_castSucc_iff.mpr (lt_of_not_ge hlt))
      have hpos : Y (colMax I hI (X.blockOf x)).castSucc < Y (colMax I hI (X.blockOf x)).succ :=
        Y.strictMono (colMax I hI (X.blockOf x)).castSucc_lt_succ
      omega
  · rw [SixVertexConfig.extendFullSquare_def]
    split_ifs with hm
    · exact (cfg.top_bdry ⟨(x, y), hm⟩ (fun y' hy' ↦ absurd y'.isLt (by dsimp at hy'; omega))).mpr
        fun y' _ ↦ Fin.le_def.mpr (by have := y'.isLt; dsimp; omega)
    · rw [outsideCorner_topEdge, decide_eq_true_eq]
      rw [inDiscreteDomain_col_iff X Y hI] at hm
      obtain ⟨hlt, _⟩ := col_interval_bounds X Y hI x
      have hge : Y (colMax I hI (X.blockOf x)).succ ≤ y.val := by
        by_contra hlt'; exact hm ⟨by omega, Nat.lt_of_not_le hlt'⟩
      obtain ⟨_, hby⟩ := Y.mem_blockOf y
      by_contra hle
      have hm_le : Y (Y.blockOf y).succ ≤ Y (colMax I hI (X.blockOf x)).succ :=
        Y.monotone (Fin.succ_le_succ_iff.mpr (le_of_not_gt hle))
      omega

/-- Occupancy of the vertical dual-grid edge `(x, j)` (`x : Fin N, j : Fin (N + 1)`) in the
canonical DWBC extension of `cfg`. -/
def SixVertexConfig.vertEdge {k l N : ℕ} {X : DiscreteGrid k N} {Y : DiscreteGrid l N}
    {I : Matrix (Fin k) (Fin l) Bool} (cfg : SixVertexConfig X Y I) (hI : IsConvexArray I)
    (x : Fin N) (j : Fin (N + 1)) : Bool :=
  if hj : j.val < N then (cfg.extendFullSquare hI (x, ⟨j.val, hj⟩)).bottomEdge
  else true

/-- Definitional unfolding of `SixVertexConfig.vertEdge`. -/
theorem SixVertexConfig.vertEdge_def {k l N : ℕ} {X : DiscreteGrid k N} {Y : DiscreteGrid l N}
    {I : Matrix (Fin k) (Fin l) Bool} (cfg : SixVertexConfig X Y I) (hI : IsConvexArray I)
    (x : Fin N) (j : Fin (N + 1)) :
    cfg.vertEdge hI x j =
      if hj : j.val < N then (cfg.extendFullSquare hI (x, ⟨j.val, hj⟩)).bottomEdge
      else true := rfl

private lemma vertEdge_castSucc {k l N : ℕ} {X : DiscreteGrid k N} {Y : DiscreteGrid l N}
    {I : Matrix (Fin k) (Fin l) Bool} (cfg : SixVertexConfig X Y I) (hI : IsConvexArray I)
    (x y : Fin N) :
    cfg.vertEdge hI x y.castSucc = (cfg.extendFullSquare hI (x, y)).bottomEdge := by
  simp [SixVertexConfig.vertEdge_def, y.isLt]

private lemma vertEdge_succ {k l N : ℕ} {X : DiscreteGrid k N} {Y : DiscreteGrid l N}
    {I : Matrix (Fin k) (Fin l) Bool} (cfg : SixVertexConfig X Y I) (hI : IsConvexArray I)
    (x y : Fin N) :
    cfg.vertEdge hI x y.succ = (cfg.extendFullSquare hI (x, y)).topEdge := by
  rw [SixVertexConfig.vertEdge_def]
  split_ifs with hj
  · exact (cfg.extendFullSquare_vert_compat hI x y ⟨y.val + 1, hj⟩ rfl).symm
  · simp only [Fin.val_succ] at hj
    have hyN : y.val + 1 = N := by have := y.isLt; omega
    exact ((extendFullSquare_walls cfg hI).2.2.2 x y hyN).symm

/-- **Definition 2.5 (`Definition_Height_function`, `6v_perm4.tex:254-256`)**: the six-vertex
height function `H(i + 1/2, j + 1/2)` on dual vertices `Fin (N + 1) × Fin (N + 1)`, counting paths
crossed from `(i + 1/2, j + 1/2)` to the bottom-right corner `(N + 1/2, 1/2)`. -/
def sixVertexHeight {k l N : ℕ} {X : DiscreteGrid k N} {Y : DiscreteGrid l N}
    {I : Matrix (Fin k) (Fin l) Bool} (cfg : SixVertexConfig X Y I) (hI : IsConvexArray I)
    (p : Fin (N + 1) × Fin (N + 1)) : ℕ :=
  ∑ x : Fin N, if p.1.val ≤ x.val ∧ cfg.vertEdge hI x p.2 = true then 1 else 0

/-- Definitional unfolding of `sixVertexHeight`. -/
theorem sixVertexHeight_def {k l N : ℕ} {X : DiscreteGrid k N} {Y : DiscreteGrid l N}
    {I : Matrix (Fin k) (Fin l) Bool} (cfg : SixVertexConfig X Y I) (hI : IsConvexArray I)
    (p : Fin (N + 1) × Fin (N + 1)) :
    sixVertexHeight cfg hI p =
      ∑ x : Fin N, if p.1.val ≤ x.val ∧ cfg.vertEdge hI x p.2 = true then 1 else 0 := rfl

/-- Horizontal step rule of `sixVertexHeight`: moving one unit left across vertical edge `(x, j)`
increases `H` by `1` iff `(x, j)` is occupied. -/
theorem sixVertexHeight_horiz_step {k l N : ℕ} {X : DiscreteGrid k N} {Y : DiscreteGrid l N}
    {I : Matrix (Fin k) (Fin l) Bool} (cfg : SixVertexConfig X Y I) (hI : IsConvexArray I)
    (x : Fin N) (j : Fin (N + 1)) :
    sixVertexHeight cfg hI (x.castSucc, j) =
      sixVertexHeight cfg hI (x.succ, j) + (if cfg.vertEdge hI x j = true then 1 else 0) := by
  rw [sixVertexHeight_def, sixVertexHeight_def]
  have hterm : ∀ x' : Fin N,
      (if x.val ≤ x'.val ∧ cfg.vertEdge hI x' j = true then (1 : ℕ) else 0) =
      (if x.val + 1 ≤ x'.val ∧ cfg.vertEdge hI x' j = true then 1 else 0) +
      (if x' = x then (if cfg.vertEdge hI x j = true then 1 else 0) else 0) := fun x' ↦ by
    by_cases h1 : x' = x
    · subst h1; simp
    · have hne : x'.val ≠ x.val := Fin.val_ne_of_ne h1
      have hiff : x.val ≤ x'.val ↔ x.val + 1 ≤ x'.val := by omega
      simp [h1, hiff]
  simp_rw [Fin.val_castSucc, Fin.val_succ, hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

/-- Vertical step rule of `sixVertexHeight`: moving one unit up across horizontal edge `(i, y)`
increases `H` by `1` iff `(i, y)` is occupied (via telescoping the ice rule across row `y`). -/
theorem sixVertexHeight_vert_step {k l N : ℕ} {X : DiscreteGrid k N} {Y : DiscreteGrid l N}
    {I : Matrix (Fin k) (Fin l) Bool} (cfg : SixVertexConfig X Y I) (hI : IsConvexArray I)
    (i : Fin (N + 1)) (y : Fin N) :
    sixVertexHeight cfg hI (i, y.succ) =
      sixVertexHeight cfg hI (i, y.castSucc) +
        if hi : i.val < N then
          if (cfg.extendFullSquare hI (⟨i.val, hi⟩, y)).leftEdge = true then 1 else 0
        else 0 := by
  rw [sixVertexHeight_def, sixVertexHeight_def]
  simp_rw [vertEdge_succ, vertEdge_castSucc]
  -- Telescope `(L + B) = (R + T)` from `x = N - 1` down to `i`.
  have hrec : ∀ m : ℕ, (hm : m ≤ N) →
      (∑ x : Fin N, if N - m ≤ x.val ∧ (cfg.extendFullSquare hI (x, y)).topEdge = true then 1
        else 0) =
      (∑ x : Fin N, if N - m ≤ x.val ∧ (cfg.extendFullSquare hI (x, y)).bottomEdge = true then 1
        else 0) +
      if hm_pos : 0 < m then
        if (cfg.extendFullSquare hI (⟨N - m, Nat.sub_lt (hm_pos.trans_le hm) hm_pos⟩, y)).leftEdge =
          true then 1 else 0
      else 0 := by
    intro m hm
    induction m with
    | zero =>
      have hfalse : ∀ x : Fin N, ¬ (N ≤ x.val) := fun x ↦ not_le.mpr x.isLt
      simp [hfalse]
    | succ m ih =>
      let x₀ : Fin N := ⟨N - (m + 1), by omega⟩
      have hsplit : ∀ f : Fin N → Bool,
          (∑ x : Fin N, if N - (m + 1) ≤ x.val ∧ f x = true then (1 : ℕ) else 0) =
            (if f x₀ = true then 1 else 0) +
              ∑ x : Fin N, if N - m ≤ x.val ∧ f x = true then 1 else 0 := fun f ↦ by
        have ht : ∀ x : Fin N,
            (if N - (m + 1) ≤ x.val ∧ f x = true then (1 : ℕ) else 0) =
              (if x = x₀ then (if f x₀ = true then 1 else 0) else 0) +
                (if N - m ≤ x.val ∧ f x = true then 1 else 0) := fun x ↦ by
          by_cases hx : x = x₀
          · subst hx
            have hn : ¬ (N - m ≤ x₀.val) := by dsimp [x₀]; omega
            have hle0 : N - (m + 1) ≤ x₀.val := le_rfl
            simp [hn, hle0]
          · have hne : x.val ≠ N - (m + 1) := fun hv ↦ hx (Fin.ext hv)
            have hiff : N - (m + 1) ≤ x.val ↔ N - m ≤ x.val := by omega
            simp [hx, hiff]
        simp_rw [ht, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      rw [hsplit (fun x ↦ (cfg.extendFullSquare hI (x, y)).topEdge),
        hsplit (fun x ↦ (cfg.extendFullSquare hI (x, y)).bottomEdge), ih (by omega)]
      have hice := (cfg.extendFullSquare hI (x₀, y)).ice_rule
      by_cases hm0 : m = 0
      · subst hm0
        have hr0 : (cfg.extendFullSquare hI (x₀, y)).rightEdge = false :=
          (extendFullSquare_walls cfg hI).2.1 x₀ y (by dsimp [x₀]; omega)
        simp only [hr0, Bool.false_eq_true, ↓reduceIte, zero_add] at hice
        dsimp only [x₀] at hice
        simp only [lt_irrefl, ↓reduceDIte, Nat.succ_pos', x₀]
        omega
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        have hcomp := cfg.extendFullSquare_horiz_compat hI x₀ ⟨N - m, by omega⟩ y
          (by dsimp [x₀]; omega)
        dsimp only [x₀] at hice hcomp
        simp only [hm_pos, ↓reduceDIte, Nat.succ_pos', ← hcomp, x₀]
        omega
  have hle_i : i.val ≤ N := Nat.le_of_lt_succ i.isLt
  have h := hrec (N - i.val) (Nat.sub_le N i.val)
  have hsub : N - (N - i.val) = i.val := Nat.sub_sub_self hle_i
  by_cases hi : i.val < N
  · have hm_pos : 0 < N - i.val := Nat.sub_pos_of_lt hi
    simpa [hsub, hi, hm_pos] using h
  · have hi_eq : i.val = N := by omega
    simpa [hsub, hi, hi_eq] using h

/-- Boundary values of `sixVertexHeight` on the four outer walls of `[0, N]²` (`6v_perm4.tex:256`,
matching `h(x, 0) = 0`, `h(x, 1) = 1 - x`, `h(0, y) = y`, `h(1, y) = 0`). -/
theorem sixVertexHeight_outer_boundary {k l N : ℕ} {X : DiscreteGrid k N} {Y : DiscreteGrid l N}
    {I : Matrix (Fin k) (Fin l) Bool} (cfg : SixVertexConfig X Y I) (hI : IsConvexArray I) :
    (∀ i : Fin (N + 1), sixVertexHeight cfg hI (i, 0) = 0) ∧
    (∀ i : Fin (N + 1), sixVertexHeight cfg hI (i, Fin.last N) = N - i.val) ∧
    (∀ j : Fin (N + 1), sixVertexHeight cfg hI (0, j) = j.val) ∧
    (∀ j : Fin (N + 1), sixVertexHeight cfg hI (Fin.last N, j) = 0) := by
  have hbot0 : ∀ i : Fin (N + 1), sixVertexHeight cfg hI (i, 0) = 0 := fun i ↦ by
    rw [sixVertexHeight_def]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hv0 : cfg.vertEdge hI x 0 = false := by
      rw [SixVertexConfig.vertEdge_def]
      have h0 : (0 : Fin (N + 1)).val < N := Nat.zero_le x.val |>.trans_lt x.isLt
      simp only [h0, ↓reduceDIte]
      exact (extendFullSquare_walls cfg hI).2.2.1 x ⟨0, h0⟩ rfl
    simp [hv0]
  refine ⟨hbot0, fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [sixVertexHeight_def]
    have htrue : ∀ x : Fin N, cfg.vertEdge hI x (Fin.last N) = true := fun x ↦ by
      simp [SixVertexConfig.vertEdge_def]
    simp_rw [htrue, and_true, Finset.sum_boole, Nat.cast_id]
    have heq : (Finset.univ.filter fun x : Fin N ↦ i.val ≤ x.val).card +
        (Finset.univ.filter fun x : Fin N ↦ x.val < i.val).card = N := by
      rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_ge h1 h2)]
      have hunion : (Finset.univ.filter fun x : Fin N ↦ i.val ≤ x.val) ∪
          (Finset.univ.filter fun x : Fin N ↦ x.val < i.val) = Finset.univ := by
        ext x; simp [le_or_gt i.val x.val]
      rw [hunion, Finset.card_univ, Fintype.card_fin]
    have hlt_card : (Finset.univ.filter fun x : Fin N ↦ x.val < i.val).card = i.val := by
      rw [Fin.card_filter_val_lt, Nat.min_eq_right (Nat.le_of_lt_succ i.isLt)]
    rw [hlt_card] at heq; omega
  · refine Fin.induction (hbot0 0) (fun y ih ↦ ?_) j
    rw [sixVertexHeight_vert_step, ih]
    have hN : 0 < N := Nat.zero_le y.val |>.trans_lt y.isLt
    simp [(extendFullSquare_walls cfg hI).1 ⟨0, hN⟩ y rfl, hN]
  · rw [sixVertexHeight_def]
    exact Finset.sum_eq_zero fun x _ ↦ by simp [not_le.mpr x.isLt]

/-- Configuration-independence of `sixVertexHeight` outside/along the right boundary of
`Ω^{X,Y,I}` (`6v_perm4.tex:256`). -/
theorem sixVertexHeight_eq_of_outside_right {k l N : ℕ} {X : DiscreteGrid k N}
    {Y : DiscreteGrid l N} {I : Matrix (Fin k) (Fin l) Bool}
    (cfg₁ cfg₂ : SixVertexConfig X Y I) (hI : IsConvexArray I) (p : Fin (N + 1) × Fin (N + 1))
    (hout : ∀ (x : Fin N) (hj : p.2.val < N),
      p.1.val ≤ x.val → ¬ inDiscreteDomain X Y I (x, ⟨p.2.val, hj⟩)) :
    sixVertexHeight cfg₁ hI p = sixVertexHeight cfg₂ hI p := by
  rw [sixVertexHeight_def, sixVertexHeight_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : p.1.val ≤ x.val
  · have hv : cfg₁.vertEdge hI x p.2 = cfg₂.vertEdge hI x p.2 := by
      rw [SixVertexConfig.vertEdge_def, SixVertexConfig.vertEdge_def]
      split_ifs with hj
      · have hnot := hout x hj hx
        rw [SixVertexConfig.extendFullSquare_def, SixVertexConfig.extendFullSquare_def]
        simp only [hnot, ↓reduceDIte]
      · rfl
    rw [hv]
  · simp [hx]

/-- Explicit Lebesgue density `μ_σ(x, y) = N ∑_{m=1}^N 1_{σ(m)/N < x ≤ (σ(m)+1)/N}
1_{m/N < y ≤ (m+1)/N}` of `permPermuton σ` (`eq_def_permuton`, `6v_perm4.tex:320`). -/
def permPermutonDensity {N : ℕ} (σ : Equiv.Perm (Fin N)) (p : ℝ × ℝ) : ℝ :=
  (N : ℝ) * ∑ m : Fin N,
    if p ∈ Set.Ioc ((σ m : ℝ) / N) (((σ m : ℝ) + 1) / N) ×ˢ
        Set.Ioc ((m : ℝ) / N) (((m : ℝ) + 1) / N)
      then 1 else 0

/-- Definitional unfolding of `permPermutonDensity`. -/
theorem permPermutonDensity_def {N : ℕ} (σ : Equiv.Perm (Fin N)) (p : ℝ × ℝ) :
    permPermutonDensity σ p =
      (N : ℝ) * ∑ m : Fin N,
        if p ∈ Set.Ioc ((σ m : ℝ) / N) (((σ m : ℝ) + 1) / N) ×ˢ
            Set.Ioc ((m : ℝ) / N) (((m : ℝ) + 1) / N)
          then 1 else 0 := rfl

private lemma real_empiricalPermutonMeasure_rect {N : ℕ} [NeZero N] (σ : Equiv.Perm (Fin N))
    (x y : ℝ) :
    (empiricalPermutonMeasure σ.symm).real (Set.Icc x 1 ×ˢ Set.Icc 0 y) =
      ∑ m : Fin N, (N : ℝ) *
        (Real.toNNReal (min (((σ m : ℝ) + 1) / N) 1 - max ((σ m : ℝ) / N) x) : ℝ) *
        (Real.toNNReal (min (((m : ℝ) + 1) / N) y - max ((m : ℝ) / N) 0) : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [empiricalPermutonMeasure_def]
  have hsum_app : ∀ (s : Finset (Fin N)) (μ : Fin N → Measure (ℝ × ℝ)) (A : Set (ℝ × ℝ)),
      (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := fun s μ A ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
  have hfin : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      (ENNReal.ofReal (N : ℝ) • volume.restrict (empiricalCell N i (σ.symm i)))
        (Set.Icc x 1 ×ˢ Set.Icc 0 y) ≠ ⊤ := fun i _ ↦ by
    rw [smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurableSet_Icc.prod measurableSet_Icc)]
    have hc : volume (empiricalCell N i (σ.symm i)) ≠ ⊤ := by
      rw [volume_empiricalCell]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top hc (measure_mono Set.inter_subset_right))
  rw [measureReal_def, hsum_app, ENNReal.toReal_sum hfin, ← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [σ.symm_apply_apply, smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurableSet_Icc.prod measurableSet_Icc),
    Set.inter_comm, empiricalCell_def, Set.prod_inter_prod, Measure.volume_eq_prod,
    Measure.prod_prod, ENNReal.toReal_mul, ENNReal.toReal_ofReal hN_pos.le,
    ENNReal.toReal_mul, Set.Icc_inter_Icc, Set.Icc_inter_Icc,
    Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  simp only [Real.coe_toNNReal', mul_assoc]

private lemma setIntegral_Ioc_sum_ite {N : ℕ} (a b : ℝ) (c : Fin N → ℝ) (A B : Fin N → ℝ) :
    (∫ z in Set.Ioc a b, ∑ m : Fin N, if z ∈ Set.Ioc (A m) (B m) then c m else 0) =
      ∑ m : Fin N, c m * volume.real (Set.Ioc a b ∩ Set.Ioc (A m) (B m)) := by
  have hfin : volume (Set.Ioc a b) ≠ ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hind : ∀ m : Fin N, (fun z : ℝ ↦ if z ∈ Set.Ioc (A m) (B m) then c m else 0) =
      (Set.Ioc (A m) (B m)).indicator (fun _ ↦ c m) := fun m ↦ by ext z; simp [Set.indicator]
  have hrec : ∀ u : Finset (Fin N),
      IntegrableOn (fun z : ℝ ↦ ∑ m ∈ u, if z ∈ Set.Ioc (A m) (B m) then c m else 0)
        (Set.Ioc a b) volume ∧
      (∫ z in Set.Ioc a b, ∑ m ∈ u, if z ∈ Set.Ioc (A m) (B m) then c m else 0) =
        ∑ m ∈ u, c m * volume.real (Set.Ioc a b ∩ Set.Ioc (A m) (B m)) := by
    intro u
    induction u using Finset.induction with
    | empty => simp
    | insert m u hmu ih =>
      have hm_int : IntegrableOn (fun z : ℝ ↦ if z ∈ Set.Ioc (A m) (B m) then c m else 0)
          (Set.Ioc a b) volume := by
        rw [hind m]; exact (integrableOn_const (hs := hfin)).indicator measurableSet_Ioc
      simp_rw [Finset.sum_insert hmu]
      refine ⟨hm_int.add ih.1, ?_⟩
      rw [integral_add hm_int ih.1, ih.2, hind m, setIntegral_indicator measurableSet_Ioc,
        setIntegral_const, smul_eq_mul, mul_comm, Set.inter_comm]
  exact (hrec Finset.univ).2

/-- Iterated integral representation `permHeightFun σ x y = ∫₀^y ∫_x^1 permPermutonDensity σ (s, t)
ds dt` (`6v_perm4.tex:361, 389`). -/
theorem permHeightFun_eq_integral_permPermutonDensity {N : ℕ} [NeZero N] (σ : Equiv.Perm (Fin N))
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    permHeightFun σ x y =
      ∫ t in (0 : ℝ)..y, ∫ s in x..1, permPermutonDensity σ (s, t) := by
  rw [permHeightFun_apply_of_mem σ hx hy, permPermuton_eq_empiricalPermuton_symm,
    toMeasure_empiricalPermuton, real_empiricalPermutonMeasure_rect]
  have hlhs : (∑ m : Fin N, (N : ℝ) *
      (Real.toNNReal (min (((σ m : ℝ) + 1) / N) 1 - max ((σ m : ℝ) / N) x) : ℝ) *
      (Real.toNNReal (min (((m : ℝ) + 1) / N) y - max ((m : ℝ) / N) 0) : ℝ)) =
      ∑ m : Fin N, (N : ℝ) *
        (volume.real (Set.Ioc x 1 ∩ Set.Ioc ((σ m : ℝ) / N) (((σ m : ℝ) + 1) / N)) *
         volume.real (Set.Ioc 0 y ∩ Set.Ioc ((m : ℝ) / N) (((m : ℝ) + 1) / N))) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [measureReal_def, measureReal_def, Set.inter_comm (Set.Ioc x 1),
      Set.inter_comm (Set.Ioc 0 y), Set.Ioc_inter_Ioc, Set.Ioc_inter_Ioc,
      Real.volume_Ioc, Real.volume_Ioc, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', mul_assoc]
    simp only [Real.coe_toNNReal']
  rw [hlhs]
  have hinter_s : ∀ (t : ℝ),
      (∫ s in x..1, permPermutonDensity σ (s, t)) =
        ∑ m : Fin N, if t ∈ Set.Ioc ((m : ℝ) / N) (((m : ℝ) + 1) / N) then
          (N : ℝ) * volume.real (Set.Ioc x 1 ∩ Set.Ioc ((σ m : ℝ) / N) (((σ m : ℝ) + 1) / N))
        else 0 := fun t ↦ by
    have hpt : ∀ s : ℝ, permPermutonDensity σ (s, t) =
        ∑ m : Fin N, if s ∈ Set.Ioc ((σ m : ℝ) / N) (((σ m : ℝ) + 1) / N) then
          (if t ∈ Set.Ioc ((m : ℝ) / N) (((m : ℝ) + 1) / N) then (N : ℝ) else 0) else 0 :=
      fun s ↦ by
        rw [permPermutonDensity_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hs : s ∈ Set.Ioc ((σ m : ℝ) / N) (((σ m : ℝ) + 1) / N) <;>
          by_cases ht : t ∈ Set.Ioc ((m : ℝ) / N) (((m : ℝ) + 1) / N) <;>
          simp [hs, ht]
    simp_rw [hpt, intervalIntegral.integral_of_le hx.2]
    rw [setIntegral_Ioc_sum_ite]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> ring
  simp_rw [hinter_s, intervalIntegral.integral_of_le hy.1]
  rw [setIntegral_Ioc_sum_ite]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- **Proposition 2.13 (`Proposition_Height_to_Permuton`, `eq_height_to_permuton`,
`6v_perm4.tex:358-363`)**: under the correspondence `degenerateSixVertexEquivRestrictedPerm`, for
every dual lattice point `(i, j) : Fin (N + 1) × Fin (N + 1)`, the normalized six-vertex height
`H(i + 1/2, j + 1/2) / N` equals `permHeightFun σ (i / N) (j / N) = ∫₀^{j/N} ∫_{i/N}^1
permPermutonDensity σ (s, t) ds dt`. -/
theorem proposition_height_to_permuton {k l N : ℕ} [NeZero N] (X : DiscreteGrid k N)
    (Y : DiscreteGrid l N) (I : Matrix (Fin k) (Fin l) Bool) (hI : IsConvexArray I)
    (cfg : DegenerateSixVertexConfig X Y I) (i j : Fin (N + 1)) :
    let σ := (degenerateSixVertexEquivRestrictedPerm X Y I hI cfg).1
    (sixVertexHeight cfg.toSixVertexConfig hI (i, j) : ℝ) / N =
      permHeightFun σ ((i : ℝ) / N) ((j : ℝ) / N) ∧
    (sixVertexHeight cfg.toSixVertexConfig hI (i, j) : ℝ) / N =
      ∫ t in (0 : ℝ)..((j : ℝ) / N),
        ∫ s in ((i : ℝ) / N)..1, permPermutonDensity σ (s, t) := by
  intro σ
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hi_mem : ((i : ℝ) / N) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le,
     (div_le_one hN_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ i.isLt)⟩
  have hj_mem : ((j : ℝ) / N) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le,
     (div_le_one hN_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ j.isLt)⟩
  suffices h1 : (sixVertexHeight cfg.toSixVertexConfig hI (i, j) : ℝ) / N =
      permHeightFun σ ((i : ℝ) / N) ((j : ℝ) / N) by
    exact ⟨h1, h1.trans (permHeightFun_eq_integral_permPermutonDensity σ hi_mem hj_mem)⟩
  have hcfg : cfg = degenerateConfigOfRestrictedPerm X Y hI σ
      (degenerateSixVertexEquivRestrictedPerm X Y I hI cfg).2 :=
    ((degenerateSixVertexEquivRestrictedPerm X Y I hI).left_inv cfg).symm
  have hext : ∀ p : Fin N × Fin N,
      cfg.toSixVertexConfig.extendFullSquare hI p = fullSquareVertexType σ p := fun p ↦ by
    rw [SixVertexConfig.extendFullSquare_def]
    split_ifs with hp
    · rw [hcfg]; rfl
    · exact (fullSquareVertexType_eq_outside X Y hI
        (degenerateSixVertexEquivRestrictedPerm X Y I hI cfg).2 hp).symm
  have hvert : ∀ x : Fin N, cfg.toSixVertexConfig.vertEdge hI x j =
      decide ((σ.symm x).val < j.val) := fun x ↦ by
    rw [SixVertexConfig.vertEdge_def]
    split_ifs with hj
    · rw [hext]
      exact congrArg (fun e ↦ e.2.2.1) (edges_fullSquareVertexType σ (x, ⟨j.val, hj⟩))
    · have hjN : j.val = N := by have := Nat.le_of_lt_succ j.isLt; omega
      simp [hjN, (σ.symm x).isLt]
  have hcount : sixVertexHeight cfg.toSixVertexConfig hI (i, j) =
      ∑ m : Fin N, if i.val ≤ (σ m).val ∧ m.val < j.val then 1 else 0 := by
    rw [sixVertexHeight_def]
    simp_rw [hvert, decide_eq_true_eq]
    rw [← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl fun m _ ↦ by simp
  rw [hcount, permHeightFun_apply_of_mem σ hi_mem hj_mem,
    permPermuton_eq_empiricalPermuton_symm, toMeasure_empiricalPermuton,
    real_empiricalPermutonMeasure_rect, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hcond : i.val ≤ (σ m).val ∧ m.val < j.val
  · simp only [hcond, and_self, ↓reduceIte, Nat.cast_one]
    have hx_max : max ((σ m : ℝ) / N) ((i : ℝ) / N) = (σ m : ℝ) / N :=
      max_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast hcond.1) hN_pos.le)
    have hx_min : min (((σ m : ℝ) + 1) / N) 1 = ((σ m : ℝ) + 1) / N :=
      min_eq_left ((div_le_one hN_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt (σ m).isLt))
    have hy_max : max ((m : ℝ) / N) 0 = (m : ℝ) / N :=
      max_eq_left (div_nonneg (Nat.cast_nonneg _) hN_pos.le)
    have hy_min : min (((m : ℝ) + 1) / N) ((j : ℝ) / N) = ((m : ℝ) + 1) / N :=
      min_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hcond.2)
        hN_pos.le)
    rw [hx_max, hx_min, hy_max, hy_min]
    have hstep1 : ((σ m : ℝ) + 1) / N - (σ m : ℝ) / N = (N : ℝ)⁻¹ := by field_simp [hN_ne]; ring
    have hstep2 : ((m : ℝ) + 1) / N - (m : ℝ) / N = (N : ℝ)⁻¹ := by field_simp [hN_ne]; ring
    rw [hstep1, hstep2, Real.coe_toNNReal _ (inv_nonneg.mpr hN_pos.le)]
    field_simp [hN_ne]
  · simp only [hcond, ↓reduceIte, Nat.cast_zero, zero_div]
    by_cases h1 : i.val ≤ (σ m).val
    · have h2 : j.val ≤ m.val := Nat.le_of_not_lt fun hlt ↦ hcond ⟨h1, hlt⟩
      have hy0 : Real.toNNReal (min (((m : ℝ) + 1) / N) ((j : ℝ) / N) -
          max ((m : ℝ) / N) 0) = 0 := by
        rw [Real.toNNReal_eq_zero, sub_nonpos]
        exact (min_le_right _ _).trans
          ((div_le_div_of_nonneg_right (by exact_mod_cast h2) hN_pos.le).trans (le_max_left _ _))
      simp [hy0]
    · have h1' : (σ m).val + 1 ≤ i.val := by omega
      have hx0 : Real.toNNReal (min (((σ m : ℝ) + 1) / N) 1 -
          max ((σ m : ℝ) / N) ((i : ℝ) / N)) = 0 := by
        rw [Real.toNNReal_eq_zero, sub_nonpos]
        exact (min_le_left _ _).trans
          ((div_le_div_of_nonneg_right (by exact_mod_cast h1') hN_pos.le).trans
            (le_max_right _ _))
      simp [hx0]

end Papers.arxiv_2408_14446
end
