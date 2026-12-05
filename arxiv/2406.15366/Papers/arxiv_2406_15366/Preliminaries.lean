module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasile Berinde, Khairul Saleh, "New
   averaged type algorithms for solving split common fixed-point problem for demicontractive
   mappings", arXiv:2406.15366 (v1), https://arxiv.org/abs/2406.15366. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.Demiclosedness
public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging
public import PaperLib.Optimization.QuasiFejer.QuasiFejer

import Mathlib.Analysis.InnerProductSpace.Basic
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

/-!
# Preliminaries on Demicontractive Mappings and Split Common Fixed Points

This module formalizes Section 1 and Section 2 of Vasile Berinde and Khairul Saleh,
*"New averaged type algorithms for solving split common fixed-point problem for demicontractive
mappings"*, `arXiv:2406.15366v1`, under standard Lean axioms:

- **Demicontractive predicate and strictness witness**: existential demicontractivity
  `IsDemicontractive`, equivalence with existence of $\beta < 1$, inclusions from nonexpansive and
  quasi-nonexpansive maps, and the interval self-map `example1Map` on $[0, 1] \subseteq \mathbb{R}$
  that is $\frac{2}{3}$-demicontractive yet neither quasi-nonexpansive nor nonexpansive.
- **Split common fixed-point solution sets**: subset, ambient, and finite-family split common
  fixed-point loci `splitCommonFixedPointsOn`, `splitCommonFixedPoints`, and
  `familySplitCommonFixedPointsOn` associated with $A : H_1 \toL[\mathbb{R}] H_2$.
- **Krasnoselskii perturbation, Opial convergence, and operator-family lemmas**:
  $(1 + \beta/\nu - 1/\nu)$-demicontractivity of $G_\nu$ for $\nu > 0$, quasi-nonexpansiveness of
  $G_\nu$ for $\nu \in (0, 1 - \beta]$, fixed-point invariance $\mathrm{Fix}(F_\nu) =
  \mathrm{Fix}(F)$ for $\nu \in (0, 1)$, demiclosedness transfer between $F - I$, $I - F$, and
  $F_a - I$, Opial's weak convergence criterion, Moudafi's inner-product and norm-square bounds for
  quasi-nonexpansive and demicontractive Krasnoselskii averages, and Li--He's convex-combination
  averaging lemma together with demiclosedness at $0$ for averaged demicontractive families.
- **Statement-discrepancy counterexamples**: concrete real witnesses on $H = \mathbb{R}$ showing
  the necessity of $\nu > 0$ for $(1 + \beta/\nu - 1/\nu)$-demicontractivity, common-fixed-point
  nonemptiness for convex combinations of averaged quasi-nonexpansive maps, and squared residual
  norms $\|u - S u\|^2$ in Moudafi's inequalities.

## Main declarations

- `IsDemicontractive`, `isDemicontractive_iff_exists_lt_one`,
  `IsDemicontractive.of_isQuasiNonexpansiveOn`, `IsDemicontractive.of_isNonexpansiveOn`
- `example1Map`, `mapsTo_example1Map`, `fixedPointsOn_example1Map`,
  `isDemicontractiveOn_example1Map`, `isDemicontractive_example1Map`,
  `not_isQuasiNonexpansiveOn_example1Map`, `not_isNonexpansiveOn_example1Map`
- `splitCommonFixedPointsOn`, `splitCommonFixedPoints`, `familySplitCommonFixedPointsOn`
- `isDemicontractiveOn_krasnoselskiiAvg`, `isQuasiNonexpansiveOn_krasnoselskiiAvg_of_lt`,
  `fixedPointsOn_krasnoselskiiAvg_of_mem_Ioo`, `isDemiclosedAtOn_sub_id_iff_id_sub`,
  `isDemiclosedAtOn_krasnoselskiiAvg_sub_id_iff`, `opial_weak_convergence`,
  `quasiNonexpansive_krasnoselskiiAvg_properties`, `convexCombKrasnoselskiiAvg`,
  `convexCombKrasnoselskiiAvg_properties`, `isDemiclosedAtOn_convexComb_sub_id`
- `counterexample_lemma2_1_nonpos_nu`, `counterexample_lemma2_5_disjoint_fixedPoints`,
  `counterexample_lemma2_6_part1_missing_sq`, `counterexample_lemma2_6_part2_missing_sq`

## Source correspondence

Anchored to `main.tex` (`arXiv:2406.15366v1`, lines 68--177):
- `\label{ne}`, `\label{qne}`, `\label{dc}` (Section 1 hierarchy, lines 69--89): re-uses
  `IsNonexpansiveOn`, `IsQuasiNonexpansiveOn`, and `IsDemicontractiveOn` together with
  `IsDemicontractive`, `isDemicontractive_iff_exists_lt_one`,
  `IsDemicontractive.of_isQuasiNonexpansiveOn`, and `IsDemicontractive.of_isNonexpansiveOn`.
- `\label{ex1}`, `\label{Ex1}` (Example 1.1, lines 91--100): `example1Map`, `mapsTo_example1Map`,
  `fixedPointsOn_example1Map`, `isDemicontractiveOn_example1Map`, `isDemicontractive_example1Map`,
  `not_isQuasiNonexpansiveOn_example1Map`, `not_isNonexpansiveOn_example1Map`.
- `\label{sfp}` (Split common fixed-point problem, lines 102--110, and family locus $\Omega$ in
  `\label{MT3}`, line 401): `splitCommonFixedPointsOn`, `splitCommonFixedPoints`,
  `splitCommonFixedPointsOn_univ`, `familySplitCommonFixedPointsOn`.
- `\label{L1}` (Lemma 2.1, lines 134--136): `isDemicontractiveOn_krasnoselskiiAvg`,
  `mapsTo_and_isDemicontractiveOn_krasnoselskiiAvg`, `counterexample_lemma2_1_nonpos_nu`.
- `\label{L2}` (Lemma 2.2, lines 139--141): `isQuasiNonexpansiveOn_krasnoselskiiAvg_of_lt`,
  `isQuasiNonexpansiveOn_krasnoselskiiAvg_of_mem_Ioc`,
  `mapsTo_and_isQuasiNonexpansiveOn_krasnoselskiiAvg`.
- `\label{L2a}` (Lemma 2.3, lines 143--145): `fixedPointsOn_krasnoselskiiAvg_of_mem_Ioo`.
- `\label{Opial}` (Lemma 2.4, lines 148--155): `opial_weak_convergence`,
  `opial_weak_convergence_unique`.
- `\label{LF}` (Lemma 2.5, lines 157--160): `convexCombKrasnoselskiiAvg`,
  `convexCombKrasnoselskiiAvg_properties`, `convexCombKrasnoselskiiAvg_univ_fin_properties`,
  `isDemiclosedAtOn_convexComb_sub_id`, `counterexample_lemma2_5_disjoint_fixedPoints`.
- `\label{L3}` (Lemma 2.6, lines 168--176): `quasiNonexpansive_krasnoselskiiAvg_properties`,
  `quasiNonexpansive_univ_krasnoselskiiAvg_properties`,
  `IsDemicontractiveOn.inner_sub_apply_sub_fixedPt_ge`,
  `counterexample_lemma2_6_part1_missing_sq`, `counterexample_lemma2_6_part2_missing_sq`.
-/

@[expose] public section

open Bornology Filter Set
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2406_15366

/-! ### Demicontractive Mappings and Interval Strictness Witness -/

section Demicontractive

variable {E : Type*} [NormedAddCommGroup E]

/-- A mapping $G : E \to E$ is demicontractive on $D \subseteq E$ if there exists a constant
$\beta \in (0, 1)$ such that $G$ is $\beta$-demicontractive on $D$. -/
def IsDemicontractive (D : Set E) (G : E → E) : Prop :=
  ∃ β ∈ Set.Ioo (0 : ℝ) 1, IsDemicontractiveOn D β G

/-- Definitional equality for `IsDemicontractive`. -/
theorem isDemicontractive_def (D : Set E) (G : E → E) :
    IsDemicontractive D G = (∃ β ∈ Set.Ioo (0 : ℝ) 1, IsDemicontractiveOn D β G) := rfl

@[simp, grind =]
theorem isDemicontractive_iff {D : Set E} {G : E → E} :
    IsDemicontractive D G ↔ ∃ β ∈ Set.Ioo (0 : ℝ) 1, IsDemicontractiveOn D β G := Iff.rfl

/-- A mapping $G$ is demicontractive on $D$ with a positive constant $\beta \in (0, 1)$ if and only
if it is $\beta$-demicontractive on $D$ for some $\beta < 1$. -/
theorem isDemicontractive_iff_exists_lt_one {D : Set E} {G : E → E} :
    IsDemicontractive D G ↔ ∃ β < 1, IsDemicontractiveOn D β G := by
  refine ⟨fun ⟨β, ⟨_, hβ1⟩, hG⟩ ↦ ⟨β, hβ1, hG⟩, fun ⟨β, hβ1, hG⟩ ↦ ?_⟩
  have hmax1 : max β (1 / 2) < 1 := max_lt hβ1 (by norm_num)
  exact ⟨max β (1 / 2), ⟨lt_max_of_lt_right (by norm_num), hmax1⟩,
    hG.mono_const (le_max_left _ _) hmax1⟩

/-- Every $\beta$-demicontractive mapping on $D$ is demicontractive on $D$. -/
theorem IsDemicontractive.of_isDemicontractiveOn {D : Set E} {β : ℝ} {G : E → E}
    (hG : IsDemicontractiveOn D β G) : IsDemicontractive D G :=
  isDemicontractive_iff_exists_lt_one.mpr ⟨β, (isDemicontractiveOn_iff.mp hG).2.1, hG⟩

/-- Every quasi-nonexpansive mapping on $D$ is demicontractive on $D$. -/
theorem IsDemicontractive.of_isQuasiNonexpansiveOn {D : Set E} {G : E → E}
    (hG : IsQuasiNonexpansiveOn D G) : IsDemicontractive D G :=
  ⟨1 / 2, by norm_num, hG.isDemicontractiveOn_of_nonneg (by norm_num) (by norm_num)⟩

/-- Every nonexpansive mapping on $D$ admitting a fixed point in $D$ is demicontractive on $D$. -/
theorem IsDemicontractive.of_isNonexpansiveOn {D : Set E} {G : E → E}
    (hG : IsNonexpansiveOn D G) (hFix : (fixedPointsOn D G).Nonempty) :
    IsDemicontractive D G :=
  IsDemicontractive.of_isQuasiNonexpansiveOn (hG.isQuasiNonexpansiveOn hFix)

end Demicontractive

section Example1

/-- Real interval self-map taking the value $\frac{1}{4}$ at $u = 1$ and $\frac{7}{8}$ for all
$u \ne 1$, separating demicontractive mappings from quasi-nonexpansive and nonexpansive mappings
on $[0, 1] \subseteq \mathbb{R}$. -/
noncomputable def example1Map (u : ℝ) : ℝ :=
  if u = 1 then 1 / 4 else 7 / 8

/-- Definitional equality for `example1Map`. -/
theorem example1Map_def (u : ℝ) : example1Map u = if u = 1 then 1 / 4 else 7 / 8 := rfl

@[simp]
theorem example1Map_one : example1Map 1 = 1 / 4 := by simp [example1Map]

/-- Evaluation of `example1Map` away from $u = 1$. -/
theorem example1Map_of_ne_one {u : ℝ} (hu : u ≠ 1) : example1Map u = 7 / 8 := by
  simp [example1Map, hu]

/-- On $[0, 1)$, `example1Map` takes the constant value $\frac{7}{8}$. -/
theorem example1Map_of_mem_Ico {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) : example1Map u = 7 / 8 :=
  example1Map_of_ne_one hu.2.ne

/-- `example1Map` maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_example1Map : Set.MapsTo example1Map (Set.Icc 0 1) (Set.Icc 0 1) := by
  intro u _; dsimp [example1Map]; split_ifs <;> norm_num

/-- The fixed-point set of `example1Map` on $[0, 1]$ is the singleton $\{\frac{7}{8}\}$. -/
theorem fixedPointsOn_example1Map : fixedPointsOn (Set.Icc 0 1) example1Map = {7 / 8} := by
  ext u
  rw [mem_fixedPointsOn_iff, Set.mem_singleton_iff, Function.IsFixedPt]
  refine ⟨fun ⟨_, hfp⟩ ↦ ?_, fun hu ↦ ?_⟩
  · by_cases hu1 : u = 1
    · subst hu1; rw [example1Map_one] at hfp; norm_num at hfp
    · rw [example1Map_of_ne_one hu1] at hfp; exact hfp.symm
  · subst hu; exact ⟨by norm_num, example1Map_of_ne_one (by norm_num)⟩

/-- `example1Map` is $\frac{2}{3}$-demicontractive on $[0, 1]$. -/
theorem isDemicontractiveOn_example1Map :
    IsDemicontractiveOn (Set.Icc 0 1) (2 / 3) example1Map := by
  rw [isDemicontractiveOn_iff, fixedPointsOn_example1Map]
  refine ⟨Set.singleton_nonempty _, by norm_num, fun u _ v hv ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hv; subst hv
  by_cases hu1 : u = 1
  · subst hu1; rw [example1Map_one]; norm_num
  · rw [example1Map_of_ne_one hu1]; norm_num; positivity

/-- `example1Map` is demicontractive on $[0, 1]$. -/
theorem isDemicontractive_example1Map : IsDemicontractive (Set.Icc 0 1) example1Map :=
  ⟨2 / 3, by norm_num, isDemicontractiveOn_example1Map⟩

/-- `example1Map` is not quasi-nonexpansive on $[0, 1]$. -/
theorem not_isQuasiNonexpansiveOn_example1Map :
    ¬ IsQuasiNonexpansiveOn (Set.Icc 0 1) example1Map := by
  intro hqne
  have hmem : (7 / 8 : ℝ) ∈ fixedPointsOn (Set.Icc 0 1) example1Map := by
    rw [fixedPointsOn_example1Map]; exact Set.mem_singleton _
  have h1 := (isQuasiNonexpansiveOn_iff.mp hqne).2 (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) hmem
  rw [example1Map_one] at h1; norm_num at h1

/-- `example1Map` is not nonexpansive on $[0, 1]$. -/
theorem not_isNonexpansiveOn_example1Map :
    ¬ IsNonexpansiveOn (Set.Icc 0 1) example1Map := fun hne ↦
  not_isQuasiNonexpansiveOn_example1Map
    (hne.isQuasiNonexpansiveOn ⟨7 / 8, by rw [fixedPointsOn_example1Map]; rfl⟩)

end Example1

/-! ### Split Common Fixed-Point Solution Sets -/

section SplitCommonFixedPoints

variable {H₁ H₂ : Type*} [SeminormedAddCommGroup H₁] [NormedSpace ℝ H₁]
  [SeminormedAddCommGroup H₂] [NormedSpace ℝ H₂]

/-- The subset split common fixed-point locus $\{u \in D \cap \mathrm{Fix}(F) \mid
A u \in E \cap \mathrm{Fix}(G)\}$ associated with domains $D \subseteq H_1$, $E \subseteq H_2$, a
continuous linear map $A : H_1 \toL[\mathbb{R}] H_2$, and operators $F : H_1 \to H_1$,
$G : H_2 \to H_2$. -/
def splitCommonFixedPointsOn (D : Set H₁) (E : Set H₂) (A : H₁ →L[ℝ] H₂)
    (F : H₁ → H₁) (G : H₂ → H₂) : Set H₁ :=
  {u ∈ fixedPointsOn D F | A u ∈ fixedPointsOn E G}

/-- Definitional equality for `splitCommonFixedPointsOn`. -/
theorem splitCommonFixedPointsOn_def (D : Set H₁) (E : Set H₂) (A : H₁ →L[ℝ] H₂)
    (F : H₁ → H₁) (G : H₂ → H₂) :
    splitCommonFixedPointsOn D E A F G = {u ∈ fixedPointsOn D F | A u ∈ fixedPointsOn E G} := rfl

@[simp, grind =]
theorem mem_splitCommonFixedPointsOn_iff {D : Set H₁} {E : Set H₂} {A : H₁ →L[ℝ] H₂}
    {F : H₁ → H₁} {G : H₂ → H₂} {u : H₁} :
    u ∈ splitCommonFixedPointsOn D E A F G ↔ u ∈ fixedPointsOn D F ∧ A u ∈ fixedPointsOn E G :=
  Iff.rfl

/-- The ambient split common fixed-point locus $\Gamma = \{u \in \mathrm{Fix}(F) \mid
A u \in \mathrm{Fix}(G)\}$. -/
def splitCommonFixedPoints (A : H₁ →L[ℝ] H₂) (F : H₁ → H₁) (G : H₂ → H₂) : Set H₁ :=
  {u ∈ Function.fixedPoints F | A u ∈ Function.fixedPoints G}

/-- Definitional equality for `splitCommonFixedPoints`. -/
theorem splitCommonFixedPoints_def (A : H₁ →L[ℝ] H₂) (F : H₁ → H₁) (G : H₂ → H₂) :
    splitCommonFixedPoints A F G =
      {u ∈ Function.fixedPoints F | A u ∈ Function.fixedPoints G} := rfl

@[simp, grind =]
theorem mem_splitCommonFixedPoints_iff {A : H₁ →L[ℝ] H₂} {F : H₁ → H₁} {G : H₂ → H₂} {u : H₁} :
    u ∈ splitCommonFixedPoints A F G ↔
      u ∈ Function.fixedPoints F ∧ A u ∈ Function.fixedPoints G := Iff.rfl

@[simp]
theorem splitCommonFixedPointsOn_univ (A : H₁ →L[ℝ] H₂) (F : H₁ → H₁) (G : H₂ → H₂) :
    splitCommonFixedPointsOn Set.univ Set.univ A F G = splitCommonFixedPoints A F G := by
  ext u; simp

/-- Invariance of `splitCommonFixedPointsOn` under nonzero Krasnoselskii averaging of $F$ and
$G$. -/
theorem splitCommonFixedPointsOn_krasnoselskiiAvg {D : Set H₁} {E : Set H₂} (A : H₁ →L[ℝ] H₂)
    (F : H₁ → H₁) (G : H₂ → H₂) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    splitCommonFixedPointsOn D E A (krasnoselskiiAvg a F) (krasnoselskiiAvg b G) =
      splitCommonFixedPointsOn D E A F G := by
  rw [splitCommonFixedPointsOn_def, splitCommonFixedPointsOn_def,
    fixedPointsOn_krasnoselskiiAvg ha, fixedPointsOn_krasnoselskiiAvg hb]

/-- Invariance of `splitCommonFixedPoints` under nonzero Krasnoselskii averaging of $F$ and $G$. -/
theorem splitCommonFixedPoints_krasnoselskiiAvg (A : H₁ →L[ℝ] H₂) (F : H₁ → H₁) (G : H₂ → H₂)
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    splitCommonFixedPoints A (krasnoselskiiAvg a F) (krasnoselskiiAvg b G) =
      splitCommonFixedPoints A F G := by
  rw [← splitCommonFixedPointsOn_univ, ← splitCommonFixedPointsOn_univ,
    splitCommonFixedPointsOn_krasnoselskiiAvg A F G ha hb]

/-- The multi-operator split common fixed-point locus
$\Omega = \{u \in \bigcap_i (D \cap \mathrm{Fix}(F_i)) \mid
A u \in \bigcap_j (E \cap \mathrm{Fix}(G_j))\}$. -/
def familySplitCommonFixedPointsOn {ι κ : Type*} (D : Set H₁) (E : Set H₂) (A : H₁ →L[ℝ] H₂)
    (F : ι → H₁ → H₁) (G : κ → H₂ → H₂) : Set H₁ :=
  {u ∈ ⋂ i, fixedPointsOn D (F i) | A u ∈ ⋂ j, fixedPointsOn E (G j)}

/-- Definitional equality for `familySplitCommonFixedPointsOn`. -/
theorem familySplitCommonFixedPointsOn_def {ι κ : Type*} (D : Set H₁) (E : Set H₂)
    (A : H₁ →L[ℝ] H₂) (F : ι → H₁ → H₁) (G : κ → H₂ → H₂) :
    familySplitCommonFixedPointsOn D E A F G =
      {u ∈ ⋂ i, fixedPointsOn D (F i) | A u ∈ ⋂ j, fixedPointsOn E (G j)} := rfl

@[simp, grind =]
theorem mem_familySplitCommonFixedPointsOn_iff {ι κ : Type*} {D : Set H₁} {E : Set H₂}
    {A : H₁ →L[ℝ] H₂} {F : ι → H₁ → H₁} {G : κ → H₂ → H₂} {u : H₁} :
    u ∈ familySplitCommonFixedPointsOn D E A F G ↔
      u ∈ ⋂ i, fixedPointsOn D (F i) ∧ A u ∈ ⋂ j, fixedPointsOn E (G j) := Iff.rfl

end SplitCommonFixedPoints

/-! ### Krasnoselskii Perturbations, Demiclosedness Transfer, and Opial Convergence -/

section KrasnoselskiiAndDemiclosedness

/-- For any $\nu \in (0, 1)$, the subset fixed-point locus of the Krasnoselskii averaged operator
$F_\nu = (1 - \nu) I + \nu F$ on $D$ coincides with that of $F$. -/
theorem fixedPointsOn_krasnoselskiiAvg_of_mem_Ioo {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : Set E} {F : E → E} {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1) :
    fixedPointsOn D (krasnoselskiiAvg ν F) = fixedPointsOn D F :=
  fixedPointsOn_krasnoselskiiAvg hν.1.ne' D F

/-- Demiclosedness of $u \mapsto F u - u$ on $D$ at $0$ is equivalent to demiclosedness of
$u \mapsto u - F u$ on $D$ at $0$. -/
theorem isDemiclosedAtOn_sub_id_iff_id_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {F : E → E} :
    IsDemiclosedAtOn D (fun u ↦ F u - u) 0 ↔ IsDemiclosedAtOn D (fun u ↦ u - F u) 0 := by
  have h := isDemiclosedAtOn_smul_iff (C := D) (f := fun u ↦ u - F u) (y := 0)
    (c := -1) (by norm_num)
  simpa only [neg_one_smul, neg_sub, neg_zero] using h

/-- For any nonzero scalar weight $a \ne 0$, $F_a - I$ is demiclosed on $D$ at $0$ if and only if
$F - I$ is demiclosed on $D$ at $0$. -/
theorem isDemiclosedAtOn_krasnoselskiiAvg_sub_id_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {D : Set E} {F : E → E} {a : ℝ} (ha : a ≠ 0) :
    IsDemiclosedAtOn D (fun u ↦ krasnoselskiiAvg a F u - u) 0 ↔
      IsDemiclosedAtOn D (fun u ↦ F u - u) 0 := by
  have heq : (fun u ↦ krasnoselskiiAvg a F u - u) = fun u ↦ a • (F u - u) := by
    ext u; exact krasnoselskiiAvg_sub_self a F u
  simpa only [heq, smul_zero] using
    isDemiclosedAtOn_smul_iff (C := D) (f := fun u ↦ F u - u) (y := 0) ha

/-- If $F - I$ is demiclosed on $D$ at $0$, any sequence $(u_n)$ in $D$ converging weakly to $x$
with $\|F u_n - u_n\| \to 0$ has $x \in D \cap \mathrm{Fix}(F)$. -/
theorem mem_fixedPointsOn_of_isDemiclosedAtOn_sub_id {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {D : Set E} {F : E → E}
    (hdemi : IsDemiclosedAtOn D (fun u ↦ F u - u) 0) {u : ℕ → E} {x : E} (huD : ∀ n, u n ∈ D)
    (hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)))
    (hu_norm : Tendsto (fun n ↦ ‖F (u n) - u n‖) atTop (𝓝 0)) :
    x ∈ fixedPointsOn D F :=
  (isDemiclosedAtOn_sub_id_iff_id_sub.mp hdemi).mem_fixedPointsOn_of_tendsto_norm_sub_zero
    huD hu_weak hu_norm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- In a real inner product space, if $G$ is $\beta$-demicontractive on $D$ and $\nu > 0$, then
the Krasnoselskii perturbation $G_\nu = (1 - \nu) I + \nu G$ is
$(1 + \beta/\nu - 1/\nu)$-demicontractive on $D$. -/
theorem isDemicontractiveOn_krasnoselskiiAvg {D : Set H} {β ν : ℝ} {G : H → H}
    (hG : IsDemicontractiveOn D β G) (hν : 0 < ν) :
    IsDemicontractiveOn D (1 + β / ν - 1 / ν) (krasnoselskiiAvg ν G) := by
  obtain ⟨hFix, hβ, hdemi⟩ := isDemicontractiveOn_iff.mp hG
  rw [isDemicontractiveOn_iff, fixedPointsOn_krasnoselskiiAvg hν.ne']
  have hlt1 : 1 + β / ν - 1 / ν < 1 := by
    have hdiv : (β - 1) / ν < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hβ) hν
    linarith [sub_div β 1 ν]
  refine ⟨hFix, hlt1, fun u hu v hv ↦ ?_⟩
  have hstep := mul_le_mul_of_nonneg_left (hdemi hu hv) hν.le
  have hid := norm_krasnoselskiiAvg_sub_fixedPt_sq ν u (mem_fixedPointsOn_iff.mp hv).2
  have hdisp : ‖u - krasnoselskiiAvg ν G u‖ ^ 2 = ν ^ 2 * ‖u - G u‖ ^ 2 := by
    rw [norm_sub_rev, krasnoselskiiAvg_sub_self, norm_smul, Real.norm_of_nonneg hν.le,
      norm_sub_rev, mul_pow]
  have hcoef : (1 + β / ν - 1 / ν) * ν ^ 2 = ν * β - ν * (1 - ν) := by field_simp; ring
  rw [hid, hdisp, ← mul_assoc, hcoef]
  linarith

/-- Self-map and $(1 + \beta/\nu - 1/\nu)$-demicontractivity conclusion for $G_\nu$ on a convex
$G$-invariant subset $D$ when $\nu \in (0, 1]$. -/
theorem mapsTo_and_isDemicontractiveOn_krasnoselskiiAvg {D : Set H} (hD : Convex ℝ D)
    {β ν : ℝ} {G : H → H} (hMaps : Set.MapsTo G D D) (hG : IsDemicontractiveOn D β G)
    (hν : ν ∈ Set.Ioc (0 : ℝ) 1) :
    Set.MapsTo (krasnoselskiiAvg ν G) D D ∧
      IsDemicontractiveOn D (1 + β / ν - 1 / ν) (krasnoselskiiAvg ν G) :=
  ⟨mapsTo_krasnoselskiiAvg hD hMaps ⟨hν.1.le, hν.2⟩, isDemicontractiveOn_krasnoselskiiAvg hG hν.1⟩

/-- Concrete counterexample on $H = \mathbb{R}$, $D = \mathbb{R}$ showing that positivity $\nu > 0$
cannot be dropped in $(1 + \beta/\nu - 1/\nu)$-demicontractivity of $G_\nu$: for $G = 0$,
$\beta = \frac{1}{2} \in (0, 1)$, and $\nu = -1 \ne 0$, $G_\nu$ is not
$(1 + \beta/\nu - 1/\nu)$-demicontractive and the norm-square bound fails at $u = 1, v = 0$. -/
theorem counterexample_lemma2_1_nonpos_nu :
    let D : Set ℝ := Set.univ
    let G : ℝ → ℝ := fun _ ↦ 0
    let β : ℝ := 1 / 2
    let ν : ℝ := -1
    IsClosed D ∧ Convex ℝ D ∧ Set.MapsTo G D D ∧ β ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsDemicontractiveOn D β G ∧ ν ≠ 0 ∧
      ¬ IsDemicontractiveOn D (1 + β / ν - 1 / ν) (krasnoselskiiAvg ν G) ∧
      ¬ (‖krasnoselskiiAvg ν G 1 - 0‖ ^ 2 ≤
          ‖(1 : ℝ) - 0‖ ^ 2 + (1 + β / ν - 1 / ν) * ‖(1 : ℝ) - krasnoselskiiAvg ν G 1‖ ^ 2) := by
  refine ⟨isClosed_univ, convex_univ, Set.mapsTo_univ _ _, by norm_num, ?_, by norm_num, ?_, ?_⟩
  · rw [isDemicontractiveOn_iff]
    refine ⟨⟨0, Set.mem_univ 0, rfl⟩, by norm_num, fun u _ v hv ↦ ?_⟩
    have hv0 : v = 0 := hv.2.symm; subst hv0; norm_num; positivity
  · intro hdemi; have hlt := (isDemicontractiveOn_iff.mp hdemi).2.1; norm_num at hlt
  · rw [krasnoselskiiAvg_apply]; norm_num

/-- In a real inner product space, if $G$ is $\beta$-demicontractive on $D$ and
$\nu \in (0, 1 - \beta)$, then $G_\nu = (1 - \nu) I + \nu G$ is quasi-nonexpansive on $D$. -/
theorem isQuasiNonexpansiveOn_krasnoselskiiAvg_of_lt {D : Set H} {β ν : ℝ} {G : H → H}
    (hG : IsDemicontractiveOn D β G) (hν : ν ∈ Set.Ioo 0 (1 - β)) :
    IsQuasiNonexpansiveOn D (krasnoselskiiAvg ν G) :=
  hG.isQuasiNonexpansiveOn_krasnoselskiiAvg ⟨hν.1, hν.2.le⟩

/-- In a real inner product space, if $G$ is $\beta$-demicontractive on $D$ and
$\nu \in (0, 1 - \beta]$, then $G_\nu = (1 - \nu) I + \nu G$ is quasi-nonexpansive on $D$. -/
theorem isQuasiNonexpansiveOn_krasnoselskiiAvg_of_mem_Ioc {D : Set H} {β ν : ℝ} {G : H → H}
    (hG : IsDemicontractiveOn D β G) (hν : ν ∈ Set.Ioc 0 (1 - β)) :
    IsQuasiNonexpansiveOn D (krasnoselskiiAvg ν G) :=
  hG.isQuasiNonexpansiveOn_krasnoselskiiAvg hν

/-- Self-map and quasi-nonexpansiveness conclusion for $G_\nu$ on a convex $G$-invariant subset $D$
when $\beta \ge 0$ and $\nu \in (0, 1 - \beta]$. -/
theorem mapsTo_and_isQuasiNonexpansiveOn_krasnoselskiiAvg {D : Set H} (hD : Convex ℝ D)
    {β ν : ℝ} (hβ₀ : 0 ≤ β) {G : H → H} (hMaps : Set.MapsTo G D D)
    (hG : IsDemicontractiveOn D β G) (hν : ν ∈ Set.Ioc 0 (1 - β)) :
    Set.MapsTo (krasnoselskiiAvg ν G) D D ∧ IsQuasiNonexpansiveOn D (krasnoselskiiAvg ν G) :=
  ⟨mapsTo_krasnoselskiiAvg hD hMaps ⟨hν.1.le, by linarith [hν.2]⟩,
    hG.isQuasiNonexpansiveOn_krasnoselskiiAvg hν⟩

/-- Opial's weak convergence criterion with uniqueness: in a real Hilbert space, if $C \subseteq H$
is nonempty, $\lim_{p \to \infty} \|u_p - v\|$ exists for every $v \in C$, and every weak sequential
cluster point of $(u_p)$ belongs to $C$, then $(u_p)$ converges weakly to a unique $\bar{u} \in
C$. -/
theorem opial_weak_convergence_unique [CompleteSpace H] {C : Set H} (hC : C.Nonempty)
    {u : ℕ → H} (hlim : ∀ v ∈ C, ∃ l : ℝ, Tendsto (fun p ↦ ‖u p - v‖) atTop (𝓝 l))
    (hsub : Optimization.weakSeqClusterSet u ⊆ C) :
    ∃! uBar : H, uBar ∈ C ∧
      Tendsto (fun p ↦ toWeakSpace ℝ H (u p)) atTop (𝓝 (toWeakSpace ℝ H uBar)) :=
  Optimization.existsUnique_mem_and_tendsto_toWeakSpace_of_forall_tendsto_norm_sub hC hlim hsub

/-- Opial's weak convergence criterion: in a real Hilbert space, if $C \subseteq H$ is nonempty,
$\lim_{p \to \infty} \|u_p - v\|$ exists for every $v \in C$, and every weak sequential cluster
point of $(u_p)$ belongs to $C$, then there exists $\bar{u} \in C$ to which $(u_p)$ converges
weakly. -/
theorem opial_weak_convergence [CompleteSpace H] {C : Set H} (hC : C.Nonempty)
    {u : ℕ → H} (hlim : ∀ v ∈ C, ∃ l : ℝ, Tendsto (fun p ↦ ‖u p - v‖) atTop (𝓝 l))
    (hsub : Optimization.weakSeqClusterSet u ⊆ C) :
    ∃ uBar ∈ C, Tendsto (fun p ↦ toWeakSpace ℝ H (u p)) atTop (𝓝 (toWeakSpace ℝ H uBar)) :=
  let ⟨uBar, huBar, _⟩ := opial_weak_convergence_unique hC hlim hsub
  ⟨uBar, huBar⟩

end KrasnoselskiiAndDemiclosedness

/-! ### Inner-Product and Norm-Square Estimates for Averaged Operators -/

section MoudafiEstimates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Demicontractive inner-product lower bound: if $S$ is $\beta$-demicontractive on $D$, then
$\frac{1 - \beta}{2} \|u - S u\|^2 \le \langle u - S u, u - v \rangle$ for all $u \in D$ and
$v \in D \cap \mathrm{Fix}(S)$. -/
theorem IsDemicontractiveOn.inner_sub_apply_sub_fixedPt_ge {D : Set H} {β : ℝ} {S : H → H}
    (hS : IsDemicontractiveOn D β S) {u v : H} (hu : u ∈ D) (hv : v ∈ fixedPointsOn D S) :
    ((1 - β) / 2) * ‖u - S u‖ ^ 2 ≤ ⟪u - S u, u - v⟫_ℝ := by
  have hdemi := (isDemicontractiveOn_iff.mp hS).2.2 hu hv
  have hsub : S u - v = (u - v) - (u - S u) := by abel
  rw [hsub, norm_sub_sq_real] at hdemi
  have hcomm : ⟪u - v, u - S u⟫_ℝ = ⟪u - S u, u - v⟫_ℝ := real_inner_comm _ _
  linarith

/-- Demicontractive Krasnoselskii norm-square bound: if $S$ is $\beta$-demicontractive on $D$ and
$a \ge 0$, then $\|S_a u - v\|^2 \le \|u - v\|^2 - a (1 - \beta - a) \|u - S u\|^2$ for all
$u \in D$ and $v \in D \cap \mathrm{Fix}(S)$. -/
theorem IsDemicontractiveOn.norm_krasnoselskiiAvg_sub_fixedPt_sq_le {D : Set H} {β a : ℝ}
    {S : H → H} (hS : IsDemicontractiveOn D β S) (ha : 0 ≤ a) {u v : H} (hu : u ∈ D)
    (hv : v ∈ fixedPointsOn D S) :
    ‖krasnoselskiiAvg a S u - v‖ ^ 2 ≤ ‖u - v‖ ^ 2 - a * (1 - β - a) * ‖u - S u‖ ^ 2 := by
  have hstep := mul_le_mul_of_nonneg_left ((isDemicontractiveOn_iff.mp hS).2.2 hu hv) ha
  have hid := norm_krasnoselskiiAvg_sub_fixedPt_sq a u (mem_fixedPointsOn_iff.mp hv).2
  linarith

/-- For a quasi-nonexpansive map $S$ on $D$, $\frac{1}{2} \|u - S u\|^2 \le
\langle u - S u, u - v \rangle$ for all $u \in D$ and $v \in D \cap \mathrm{Fix}(S)$. -/
theorem IsQuasiNonexpansiveOn.inner_sub_apply_sub_fixedPt_ge {D : Set H} {S : H → H}
    (hS : IsQuasiNonexpansiveOn D S) {u v : H} (hu : u ∈ D) (hv : v ∈ fixedPointsOn D S) :
    (1 / 2 : ℝ) * ‖u - S u‖ ^ 2 ≤ ⟪u - S u, u - v⟫_ℝ := by
  simpa using IsDemicontractiveOn.inner_sub_apply_sub_fixedPt_ge hS.isDemicontractiveOn_zero hu hv

/-- For a quasi-nonexpansive map $S$ on $D$, $\langle u - S u, v - S u \rangle \le
\frac{1}{2} \|u - S u\|^2$ for all $u \in D$ and $v \in D \cap \mathrm{Fix}(S)$. -/
theorem IsQuasiNonexpansiveOn.inner_sub_apply_fixedPt_sub_apply_le {D : Set H} {S : H → H}
    (hS : IsQuasiNonexpansiveOn D S) {u v : H} (hu : u ∈ D) (hv : v ∈ fixedPointsOn D S) :
    ⟪u - S u, v - S u⟫_ℝ ≤ (1 / 2 : ℝ) * ‖u - S u‖ ^ 2 := by
  have h1 := IsQuasiNonexpansiveOn.inner_sub_apply_sub_fixedPt_ge hS hu hv
  have hsplit : v - S u = (u - S u) - (u - v) := by abel
  rw [hsplit, inner_sub_right, real_inner_self_eq_norm_sq]
  linarith

/-- For a quasi-nonexpansive map $S$ on $D$ and $a \ge 0$,
$\|S_a u - v\|^2 \le \|u - v\|^2 - a (1 - a) \|u - S u\|^2$ for all $u \in D$ and
$v \in D \cap \mathrm{Fix}(S)$. -/
theorem IsQuasiNonexpansiveOn.norm_krasnoselskiiAvg_sub_fixedPt_sq_le {D : Set H} {a : ℝ}
    {S : H → H} (hS : IsQuasiNonexpansiveOn D S) (ha : 0 ≤ a) {u v : H} (hu : u ∈ D)
    (hv : v ∈ fixedPointsOn D S) :
    ‖krasnoselskiiAvg a S u - v‖ ^ 2 ≤ ‖u - v‖ ^ 2 - a * (1 - a) * ‖u - S u‖ ^ 2 := by
  simpa using
    IsDemicontractiveOn.norm_krasnoselskiiAvg_sub_fixedPt_sq_le hS.isDemicontractiveOn_zero ha hu hv

/-- For a quasi-nonexpansive map $S$ on $D$ and $a \ge 0$,
$\frac{a}{2} \|u - S u\|^2 \le \langle u - S_a u, u - v \rangle$ for all $u \in D$ and
$v \in D \cap \mathrm{Fix}(S)$. -/
theorem IsQuasiNonexpansiveOn.inner_sub_krasnoselskiiAvg_sub_fixedPt_ge {D : Set H} {a : ℝ}
    {S : H → H} (hS : IsQuasiNonexpansiveOn D S) (ha : 0 ≤ a) {u v : H} (hu : u ∈ D)
    (hv : v ∈ fixedPointsOn D S) :
    (a / 2 : ℝ) * ‖u - S u‖ ^ 2 ≤ ⟪u - krasnoselskiiAvg a S u, u - v⟫_ℝ := by
  have hdisp : u - krasnoselskiiAvg a S u = a • (u - S u) := by
    rw [← neg_sub (krasnoselskiiAvg a S u) u, krasnoselskiiAvg_sub_self, ← smul_neg, neg_sub]
  rw [hdisp, real_inner_smul_left]
  have h1 := mul_le_mul_of_nonneg_left
    (IsQuasiNonexpansiveOn.inner_sub_apply_sub_fixedPt_ge hS hu hv) ha
  linarith

/-- Bundled inner-product and norm-square inequalities for the Krasnoselskii averaged operator
$S_a = (1 - a) I + a S$ of a quasi-nonexpansive map $S$ on $D \subseteq H$ with $a \in (0, 1]$,
$u \in D$, and $v \in D \cap \mathrm{Fix}(S)$. -/
theorem quasiNonexpansive_krasnoselskiiAvg_properties {D : Set H} {S : H → H}
    (hS : IsQuasiNonexpansiveOn D S) {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1) {u v : H}
    (hu : u ∈ D) (hv : v ∈ fixedPointsOn D S) :
    ((1 / 2 : ℝ) * ‖u - S u‖ ^ 2 ≤ ⟪u - S u, u - v⟫_ℝ ∧
      ⟪u - S u, v - S u⟫_ℝ ≤ (1 / 2 : ℝ) * ‖u - S u‖ ^ 2) ∧
    ‖krasnoselskiiAvg a S u - v‖ ^ 2 ≤ ‖u - v‖ ^ 2 - a * (1 - a) * ‖u - S u‖ ^ 2 ∧
    (a / 2 : ℝ) * ‖u - S u‖ ^ 2 ≤ ⟪u - krasnoselskiiAvg a S u, u - v⟫_ℝ :=
  ⟨⟨IsQuasiNonexpansiveOn.inner_sub_apply_sub_fixedPt_ge hS hu hv,
    IsQuasiNonexpansiveOn.inner_sub_apply_fixedPt_sub_apply_le hS hu hv⟩,
    IsQuasiNonexpansiveOn.norm_krasnoselskiiAvg_sub_fixedPt_sq_le hS ha.1.le hu hv,
    IsQuasiNonexpansiveOn.inner_sub_krasnoselskiiAvg_sub_fixedPt_ge hS ha.1.le hu hv⟩

/-- Whole-space specialization of `quasiNonexpansive_krasnoselskiiAvg_properties` for a globally
quasi-nonexpansive map $S : H \to H$, $a \in (0, 1]$, $u \in H$, and $v \in \mathrm{Fix}(S)$. -/
theorem quasiNonexpansive_univ_krasnoselskiiAvg_properties {S : H → H}
    (hS : IsQuasiNonexpansiveOn Set.univ S) {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (u : H) {v : H} (hv : v ∈ Function.fixedPoints S) :
    ((1 / 2 : ℝ) * ‖u - S u‖ ^ 2 ≤ ⟪u - S u, u - v⟫_ℝ ∧
      ⟪u - S u, v - S u⟫_ℝ ≤ (1 / 2 : ℝ) * ‖u - S u‖ ^ 2) ∧
    ‖krasnoselskiiAvg a S u - v‖ ^ 2 ≤ ‖u - v‖ ^ 2 - a * (1 - a) * ‖u - S u‖ ^ 2 ∧
    (a / 2 : ℝ) * ‖u - S u‖ ^ 2 ≤ ⟪u - krasnoselskiiAvg a S u, u - v⟫_ℝ :=
  quasiNonexpansive_krasnoselskiiAvg_properties hS ha (Set.mem_univ u) ⟨Set.mem_univ v, hv⟩

/-- Concrete counterexample on $H = \mathbb{R}$ showing that the exponent $2$ on $\|u - S u\|^2$ is
essential in $\langle u - S u, v - S u \rangle \le \frac{1}{2} \|u - S u\|^2$: for the reflection
$S u = -u$, $u = 2$, and $v = 0 \in \mathrm{Fix}(S)$, $\langle u - S u, v - S u \rangle = 8$ while
$\frac{1}{2} \|u - S u\| = 2$. -/
theorem counterexample_lemma2_6_part1_missing_sq :
    let S : ℝ → ℝ := fun u ↦ -u
    IsQuasiNonexpansiveOn Set.univ S ∧ (0 : ℝ) ∈ Function.fixedPoints S ∧
      ¬ (⟪(2 : ℝ) - S 2, (0 : ℝ) - S 2⟫_ℝ ≤ (1 / 2 : ℝ) * ‖(2 : ℝ) - S 2‖) := by
  refine ⟨⟨⟨0, Set.mem_univ 0, by simp [Function.IsFixedPt]⟩, fun u _ v hv ↦ ?_⟩,
    by simp [Function.IsFixedPt], by norm_num⟩
  have hv0 : v = 0 := by have h : -v = v := hv.2; linarith
  subst hv0; simp

/-- Concrete counterexample on $H = \mathbb{R}$ showing that the exponent $2$ on $\|u - S u\|^2$ is
essential in $\|S_a u - v\|^2 \le \|u - v\|^2 - a (1 - a) \|u - S u\|^2$: for $S = 0$,
$a = \frac{1}{2}$, $u = \frac{1}{10}$, and $v = 0 \in \mathrm{Fix}(S)$, $\|S_a u - v\|^2 =
\frac{1}{400}$ while $\|u - v\|^2 - a (1 - a) \|u - S u\| = -\frac{3}{200}$. -/
theorem counterexample_lemma2_6_part2_missing_sq :
    let S : ℝ → ℝ := fun _ ↦ 0
    let a : ℝ := 1 / 2
    let u : ℝ := 1 / 10
    let v : ℝ := 0
    IsQuasiNonexpansiveOn Set.univ S ∧ v ∈ Function.fixedPoints S ∧
      a ∈ Set.Ioc (0 : ℝ) 1 ∧
      ¬ (‖krasnoselskiiAvg a S u - v‖ ^ 2 ≤ ‖u - v‖ ^ 2 - a * (1 - a) * ‖u - S u‖) := by
  refine ⟨⟨⟨0, Set.mem_univ 0, rfl⟩, fun x _ p hp ↦ ?_⟩, rfl, by norm_num, ?_⟩
  · have hp0 : p = 0 := hp.2.symm; subst hp0; simp
  · rw [krasnoselskiiAvg_apply]; norm_num

end MoudafiEstimates

/-! ### Convex Combinations of Krasnoselskii Averaged Families and Demiclosedness -/

section ConvexCombKrasnoselskii

/-- Convex combination $T u = \sum_i b_i F_{a_i} u$ of Krasnoselskii averaged operators
$F_{a_i} = (1 - a_i) I + a_i F_i$ indexed by a finite type $\iota$. -/
def convexCombKrasnoselskiiAvg {H : Type*} [AddCommGroup H] [Module ℝ H] {ι : Type*} [Fintype ι]
    (b a : ι → ℝ) (F : ι → H → H) (u : H) : H :=
  ∑ i, b i • krasnoselskiiAvg (a i) (F i) u

/-- Definitional equality for `convexCombKrasnoselskiiAvg`. -/
theorem convexCombKrasnoselskiiAvg_def {H : Type*} [AddCommGroup H] [Module ℝ H] {ι : Type*}
    [Fintype ι] (b a : ι → ℝ) (F : ι → H → H) :
    convexCombKrasnoselskiiAvg b a F = fun u ↦ ∑ i, b i • krasnoselskiiAvg (a i) (F i) u := rfl

@[simp, grind =]
theorem convexCombKrasnoselskiiAvg_apply {H : Type*} [AddCommGroup H] [Module ℝ H] {ι : Type*}
    [Fintype ι] (b a : ι → ℝ) (F : ι → H → H) (u : H) :
    convexCombKrasnoselskiiAvg b a F u = ∑ i, b i • krasnoselskiiAvg (a i) (F i) u := rfl

/-- Displacement expansion $T u - u = \sum_i (b_i a_i) (F_i u - u)$ when $\sum_i b_i = 1$. -/
theorem convexCombKrasnoselskiiAvg_sub_self {H : Type*} [AddCommGroup H] [Module ℝ H] {ι : Type*}
    [Fintype ι] {b : ι → ℝ} (hb_sum : ∑ i, b i = 1) (a : ι → ℝ) (F : ι → H → H) (u : H) :
    convexCombKrasnoselskiiAvg b a F u - u = ∑ i, (b i * a i) • (F i u - u) := by
  calc convexCombKrasnoselskiiAvg b a F u - u
      = ∑ i, b i • krasnoselskiiAvg (a i) (F i) u - (∑ i, b i) • u := by
          rw [convexCombKrasnoselskiiAvg_apply, hb_sum, one_smul]
    _ = ∑ i, (b i • krasnoselskiiAvg (a i) (F i) u - b i • u) := by
          rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
    _ = ∑ i, (b i * a i) • (F i u - u) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← smul_sub, krasnoselskiiAvg_sub_self, smul_smul]

/-- Reverse displacement expansion $u - T u = \sum_i (b_i a_i) (u - F_i u)$ when
$\sum_i b_i = 1$. -/
theorem sub_convexCombKrasnoselskiiAvg {H : Type*} [AddCommGroup H] [Module ℝ H] {ι : Type*}
    [Fintype ι] {b : ι → ℝ} (hb_sum : ∑ i, b i = 1) (a : ι → ℝ) (F : ι → H → H) (u : H) :
    u - convexCombKrasnoselskiiAvg b a F u = ∑ i, (b i * a i) • (u - F i u) := by
  rw [← neg_sub (convexCombKrasnoselskiiAvg b a F u) u,
    convexCombKrasnoselskiiAvg_sub_self hb_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← smul_neg, neg_sub]

private lemma norm_sum_smul_sq_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] {b : ι → ℝ} (hb_nn : ∀ i, 0 ≤ b i) (hb_sum : ∑ i, b i = 1)
    (w : ι → E) : ‖∑ i, b i • w i‖ ^ 2 ≤ ∑ i, b i * ‖w i‖ ^ 2 := by
  have h1 : ‖∑ i, b i • w i‖ ≤ ∑ i, Real.sqrt (b i) * (Real.sqrt (b i) * ‖w i‖) := by
    refine (norm_sum_le Finset.univ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
    rw [norm_smul, Real.norm_of_nonneg (hb_nn i), ← mul_assoc, Real.mul_self_sqrt (hb_nn i)]
  calc ‖∑ i, b i • w i‖ ^ 2
      ≤ (∑ i, Real.sqrt (b i) * (Real.sqrt (b i) * ‖w i‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ i, Real.sqrt (b i) ^ 2) * ∑ i, (Real.sqrt (b i) * ‖w i‖) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ = ∑ i, b i * ‖w i‖ ^ 2 := by
        have hsq1 : ∑ i, Real.sqrt (b i) ^ 2 = 1 := by
          rw [← hb_sum]; exact Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hb_nn i)
        rw [hsq1, one_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hb_nn i)]

section HilbertFamily

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Norm-square contraction estimate for `convexCombKrasnoselskiiAvg` relative to any common fixed
point $v \in \bigcap_i (D \cap \mathrm{Fix}(F_i))$. -/
theorem norm_convexCombKrasnoselskiiAvg_sub_sq_le {ι : Type*} [Fintype ι] {D : Set H}
    {b a : ι → ℝ} {F : ι → H → H} (hF : ∀ i, IsQuasiNonexpansiveOn D (F i))
    (hb_nn : ∀ i, 0 ≤ b i) (hb_sum : ∑ i, b i = 1) (ha_nn : ∀ i, 0 ≤ a i)
    {u v : H} (hu : u ∈ D) (hv : v ∈ ⋂ i, fixedPointsOn D (F i)) :
    ‖convexCombKrasnoselskiiAvg b a F u - v‖ ^ 2 ≤
      ‖u - v‖ ^ 2 - ∑ i, b i * a i * (1 - a i) * ‖u - F i u‖ ^ 2 := by
  have hdiff : convexCombKrasnoselskiiAvg b a F u - v =
      ∑ i, b i • (krasnoselskiiAvg (a i) (F i) u - v) := by
    simp only [convexCombKrasnoselskiiAvg_apply, smul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_smul, hb_sum, one_smul]
  rw [hdiff]
  calc ‖∑ i, b i • (krasnoselskiiAvg (a i) (F i) u - v)‖ ^ 2
      ≤ ∑ i, b i * ‖krasnoselskiiAvg (a i) (F i) u - v‖ ^ 2 := norm_sum_smul_sq_le hb_nn hb_sum _
    _ ≤ ∑ i, b i * (‖u - v‖ ^ 2 - a i * (1 - a i) * ‖u - F i u‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (IsQuasiNonexpansiveOn.norm_krasnoselskiiAvg_sub_fixedPt_sq_le (hF i) (ha_nn i) hu
            (Set.mem_iInter.mp hv i)) (hb_nn i)
    _ = ‖u - v‖ ^ 2 - ∑ i, b i * a i * (1 - a i) * ‖u - F i u‖ ^ 2 := by
        have hmul : ∀ i, b i * (‖u - v‖ ^ 2 - a i * (1 - a i) * ‖u - F i u‖ ^ 2) =
            b i * ‖u - v‖ ^ 2 - b i * a i * (1 - a i) * ‖u - F i u‖ ^ 2 := fun i ↦ by ring
        simp_rw [hmul, Finset.sum_sub_distrib, ← Finset.sum_mul, hb_sum, one_mul]

/-- If $(F_i)_{i \in \iota}$ is a finite family of quasi-nonexpansive maps on $D \subseteq H$ with
nonempty common fixed-point locus $\bigcap_i (D \cap \mathrm{Fix}(F_i))$, $b_i > 0$ with
$\sum_i b_i = 1$, and $a_i \in (0, 1)$, then the fixed-point locus of
$T = \sum_i b_i F_{a_i}$ on $D$ equals $\bigcap_i (D \cap \mathrm{Fix}(F_i))$. -/
theorem fixedPointsOn_convexCombKrasnoselskiiAvg {ι : Type*} [Fintype ι] [Nonempty ι] {D : Set H}
    {b a : ι → ℝ} {F : ι → H → H} (hF : ∀ i, IsQuasiNonexpansiveOn D (F i))
    (hFix : (⋂ i, fixedPointsOn D (F i)).Nonempty) (hb_pos : ∀ i, 0 < b i)
    (hb_sum : ∑ i, b i = 1) (ha : ∀ i, a i ∈ Set.Ioo (0 : ℝ) 1) :
    fixedPointsOn D (convexCombKrasnoselskiiAvg b a F) = ⋂ i, fixedPointsOn D (F i) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  ext u
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · obtain ⟨huD, hu_fp⟩ := mem_fixedPointsOn_iff.mp hu
    obtain ⟨v, hv⟩ := hFix
    have hineq := norm_convexCombKrasnoselskiiAvg_sub_sq_le hF (fun i ↦ (hb_pos i).le) hb_sum
      (fun i ↦ (ha i).1.le) huD hv
    rw [hu_fp.eq] at hineq
    have hsum_le : ∑ i, b i * a i * (1 - a i) * ‖u - F i u‖ ^ 2 ≤ 0 := by linarith
    have hnn : ∀ i ∈ (Finset.univ : Finset ι),
        0 ≤ b i * a i * (1 - a i) * ‖u - F i u‖ ^ 2 := fun i _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (hb_pos i).le (ha i).1.le) (sub_nonneg.mpr (ha i).2.le))
        (sq_nonneg _)
    have hzero_all := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
      (le_antisymm hsum_le (Finset.sum_nonneg hnn))
    refine Set.mem_iInter.mpr fun i ↦ mem_fixedPointsOn_iff.mpr ⟨huD, ?_⟩
    have hc_pos : 0 < b i * a i * (1 - a i) :=
      mul_pos (mul_pos (hb_pos i) (ha i).1) (sub_pos.mpr (ha i).2)
    have hsq0 : ‖u - F i u‖ ^ 2 = 0 :=
      (mul_eq_zero.mp (hzero_all i (Finset.mem_univ i))).resolve_left hc_pos.ne'
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))).symm
  · have huD : u ∈ D := (mem_fixedPointsOn_iff.mp (Set.mem_iInter.mp hu i₀)).1
    refine mem_fixedPointsOn_iff.mpr ⟨huD, ?_⟩
    rw [Function.IsFixedPt, ← sub_eq_zero, convexCombKrasnoselskiiAvg_sub_self hb_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [(mem_fixedPointsOn_iff.mp (Set.mem_iInter.mp hu i)).2.eq, sub_self, smul_zero]

/-- Under the hypotheses of `fixedPointsOn_convexCombKrasnoselskiiAvg`, the convex combination
$T = \sum_i b_i F_{a_i}$ is quasi-nonexpansive on $D$. -/
theorem isQuasiNonexpansiveOn_convexCombKrasnoselskiiAvg {ι : Type*} [Fintype ι] [Nonempty ι]
    {D : Set H} {b a : ι → ℝ} {F : ι → H → H} (hF : ∀ i, IsQuasiNonexpansiveOn D (F i))
    (hFix : (⋂ i, fixedPointsOn D (F i)).Nonempty) (hb_pos : ∀ i, 0 < b i)
    (hb_sum : ∑ i, b i = 1) (ha : ∀ i, a i ∈ Set.Ioo (0 : ℝ) 1) :
    IsQuasiNonexpansiveOn D (convexCombKrasnoselskiiAvg b a F) := by
  rw [isQuasiNonexpansiveOn_iff,
    fixedPointsOn_convexCombKrasnoselskiiAvg hF hFix hb_pos hb_sum ha]
  refine ⟨hFix, fun u hu v hv ↦ ?_⟩
  have hineq := norm_convexCombKrasnoselskiiAvg_sub_sq_le hF (fun i ↦ (hb_pos i).le) hb_sum
    (fun i ↦ (ha i).1.le) hu hv
  have hsum_nn : 0 ≤ ∑ i, b i * a i * (1 - a i) * ‖u - F i u‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (hb_pos i).le (ha i).1.le) (sub_nonneg.mpr (ha i).2.le))
        (sq_nonneg _)
  exact (abs_le_of_sq_le_sq' (by linarith) (norm_nonneg _)).2

/-- Equality of common fixed-point loci $\bigcap_i (D \cap \mathrm{Fix}(F_i)) =
\bigcap_i (D \cap \mathrm{Fix}(F_{a_i}))$ when every $a_i \in (0, 1)$. -/
theorem iInter_fixedPointsOn_eq_iInter_krasnoselskiiAvg {ι : Type*} (D : Set H) {a : ι → ℝ}
    (F : ι → H → H) (ha : ∀ i, a i ∈ Set.Ioo (0 : ℝ) 1) :
    (⋂ i, fixedPointsOn D (F i)) = ⋂ i, fixedPointsOn D (krasnoselskiiAvg (a i) (F i)) :=
  Set.iInter_congr fun i ↦ (fixedPointsOn_krasnoselskiiAvg_of_mem_Ioo (ha i)).symm

/-- Bundled quasi-nonexpansiveness and fixed-point-locus characterization for a convex combination
$T = \sum_i b_i F_{a_i}$ of Krasnoselskii averaged quasi-nonexpansive operators on $D \subseteq H$
with nonempty common fixed-point set. -/
theorem convexCombKrasnoselskiiAvg_properties {ι : Type*} [Fintype ι] [Nonempty ι] {D : Set H}
    {b a : ι → ℝ} {F : ι → H → H} (hF : ∀ i, IsQuasiNonexpansiveOn D (F i))
    (hFix : (⋂ i, fixedPointsOn D (F i)).Nonempty) (hb_pos : ∀ i, 0 < b i)
    (hb_sum : ∑ i, b i = 1) (ha : ∀ i, a i ∈ Set.Ioo (0 : ℝ) 1) :
    IsQuasiNonexpansiveOn D (convexCombKrasnoselskiiAvg b a F) ∧
      fixedPointsOn D (convexCombKrasnoselskiiAvg b a F) = ⋂ i, fixedPointsOn D (F i) ∧
      (⋂ i, fixedPointsOn D (F i)) = ⋂ i, fixedPointsOn D (krasnoselskiiAvg (a i) (F i)) :=
  ⟨isQuasiNonexpansiveOn_convexCombKrasnoselskiiAvg hF hFix hb_pos hb_sum ha,
    fixedPointsOn_convexCombKrasnoselskiiAvg hF hFix hb_pos hb_sum ha,
    iInter_fixedPointsOn_eq_iInter_krasnoselskiiAvg D F ha⟩

/-- Whole-space `Fin n` specialization of `convexCombKrasnoselskiiAvg_properties` for
$F_1, \dots, F_n : H \to H$ with nonempty common fixed-point set $\bigcap_i \mathrm{Fix}(F_i)$,
$b_i > 0$ summing to $1$, and $a_i \in (0, 1)$. -/
theorem convexCombKrasnoselskiiAvg_univ_fin_properties {n : ℕ} {b a : Fin n → ℝ}
    {F : Fin n → H → H} (hF : ∀ i, IsQuasiNonexpansiveOn Set.univ (F i))
    (hFix : (⋂ i, Function.fixedPoints (F i)).Nonempty) (hb_pos : ∀ i, 0 < b i)
    (hb_sum : ∑ i, b i = 1) (ha : ∀ i, a i ∈ Set.Ioo (0 : ℝ) 1) :
    IsQuasiNonexpansiveOn Set.univ (convexCombKrasnoselskiiAvg b a F) ∧
      Function.fixedPoints (convexCombKrasnoselskiiAvg b a F) =
        ⋂ i, Function.fixedPoints (F i) ∧
      (⋂ i, Function.fixedPoints (F i)) =
        ⋂ i, Function.fixedPoints (krasnoselskiiAvg (a i) (F i)) := by
  have hne : Nonempty (Fin n) := by by_contra! h; simp at hb_sum
  have hFix_univ : (⋂ i, fixedPointsOn Set.univ (F i)).Nonempty := by
    simpa only [fixedPointsOn_univ] using hFix
  simpa only [fixedPointsOn_univ] using
    convexCombKrasnoselskiiAvg_properties hF hFix_univ hb_pos hb_sum ha

/-- Demiclosedness at $0$ on $D$ for $T - I$, where $T = \sum_i c_i F_{s_i}$ is a convex
combination ($c_i > 0$, $\sum_i c_i = 1$) of positively weighted Krasnoselskii averages ($s_i > 0$)
of $\beta$-demicontractive mappings $(F_i)$ admitting a common fixed point in $D$ and each having
$F_i - I$ demiclosed at $0$ on $D$. -/
theorem isDemiclosedAtOn_convexComb_sub_id_of_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {D : Set H} {β : ℝ} {c s : ι → ℝ} {F : ι → H → H}
    (hF : ∀ i, IsDemicontractiveOn D β (F i)) (hFix : (⋂ i, fixedPointsOn D (F i)).Nonempty)
    (hdemi : ∀ i, IsDemiclosedAtOn D (fun u ↦ F i u - u) 0) (hc_pos : ∀ i, 0 < c i)
    (hc_sum : ∑ i, c i = 1) (hs_pos : ∀ i, 0 < s i) :
    IsDemiclosedAtOn D (fun u ↦ convexCombKrasnoselskiiAvg c s F u - u) 0 := by
  rw [isDemiclosedAtOn_iff]
  intro u x huD hu_weak hu_sub
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hβ : β < 1 := (isDemicontractiveOn_iff.mp (hF i₀)).2.1
  have h1β : 0 < (1 - β) / 2 := by linarith
  obtain ⟨v, hv⟩ := hFix
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hu_weak.isBounded_range_of_toWeakSpace
  have hu_norm0 : Tendsto (fun n ↦ ‖convexCombKrasnoselskiiAvg c s F (u n) - u n‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hu_sub
  have hupper_tend :
      Tendsto (fun n ↦ ‖convexCombKrasnoselskiiAvg c s F (u n) - u n‖ * (B + ‖v‖)) atTop (𝓝 0) := by
    simpa using hu_norm0.mul_const (B + ‖v‖)
  have hsum_bound : ∀ n, ((1 - β) / 2) * ∑ j, c j * s j * ‖u n - F j (u n)‖ ^ 2 ≤
      ‖convexCombKrasnoselskiiAvg c s F (u n) - u n‖ * (B + ‖v‖) := fun n ↦ by
    have huv_le : ‖u n - v‖ ≤ B + ‖v‖ :=
      (norm_sub_le _ _).trans (add_le_add (hB (u n) (Set.mem_range_self n)) le_rfl)
    calc ((1 - β) / 2) * ∑ j, c j * s j * ‖u n - F j (u n)‖ ^ 2
        = ∑ j, (c j * s j) * (((1 - β) / 2) * ‖u n - F j (u n)‖ ^ 2) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ ∑ j, (c j * s j) * ⟪u n - F j (u n), u n - v⟫_ℝ :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (IsDemicontractiveOn.inner_sub_apply_sub_fixedPt_ge (hF j) (huD n)
              (Set.mem_iInter.mp hv j))
            (mul_pos (hc_pos j) (hs_pos j)).le
      _ = ⟪u n - convexCombKrasnoselskiiAvg c s F (u n), u n - v⟫_ℝ := by
          rw [sub_convexCombKrasnoselskiiAvg hc_sum, sum_inner]
          exact Finset.sum_congr rfl fun j _ ↦ (real_inner_smul_left _ _ _).symm
      _ ≤ ‖u n - convexCombKrasnoselskiiAvg c s F (u n)‖ * ‖u n - v‖ := real_inner_le_norm _ _
      _ = ‖convexCombKrasnoselskiiAvg c s F (u n) - u n‖ * ‖u n - v‖ := by rw [norm_sub_rev]
      _ ≤ ‖convexCombKrasnoselskiiAvg c s F (u n) - u n‖ * (B + ‖v‖) :=
          mul_le_mul_of_nonneg_left huv_le (norm_nonneg _)
  have hFi_lim : ∀ i, Tendsto (fun n ↦ F i (u n) - u n) atTop (𝓝 0) := fun i ↦ by
    set κ : ℝ := ((1 - β) / 2) * (c i * s i)
    have hκ : 0 < κ := mul_pos h1β (mul_pos (hc_pos i) (hs_pos i))
    have hsq_le : ∀ n, ‖F i (u n) - u n‖ ^ 2 ≤
        κ⁻¹ * (‖convexCombKrasnoselskiiAvg c s F (u n) - u n‖ * (B + ‖v‖)) := fun n ↦ by
      rw [le_inv_mul_iff₀ hκ, norm_sub_rev (F i (u n)) (u n)]
      have hsingle : c i * s i * ‖u n - F i (u n)‖ ^ 2 ≤
          ∑ j, c j * s j * ‖u n - F j (u n)‖ ^ 2 :=
        Finset.single_le_sum (f := fun j ↦ c j * s j * ‖u n - F j (u n)‖ ^ 2)
          (fun j _ ↦ mul_nonneg (mul_pos (hc_pos j) (hs_pos j)).le (sq_nonneg _))
          (Finset.mem_univ i)
      calc κ * ‖u n - F i (u n)‖ ^ 2
          = ((1 - β) / 2) * (c i * s i * ‖u n - F i (u n)‖ ^ 2) := by dsimp [κ]; ring
        _ ≤ ((1 - β) / 2) * ∑ j, c j * s j * ‖u n - F j (u n)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hsingle h1β.le
        _ ≤ ‖convexCombKrasnoselskiiAvg c s F (u n) - u n‖ * (B + ‖v‖) := hsum_bound n
    have hsq_tend : Tendsto (fun n ↦ ‖F i (u n) - u n‖ ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hupper_tend.const_mul κ⁻¹) (fun _ ↦ sq_nonneg _) hsq_le
    have hnorm_tend : Tendsto (fun n ↦ ‖F i (u n) - u n‖) atTop (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
      simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tend
  refine ⟨((isDemiclosedAtOn_iff.mp (hdemi i₀)) huD hu_weak (hFi_lim i₀)).1, ?_⟩
  rw [convexCombKrasnoselskiiAvg_sub_self hc_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [((isDemiclosedAtOn_iff.mp (hdemi i)) huD hu_weak (hFi_lim i)).2, smul_zero]

/-- Demiclosedness at $0$ on $D$ for $T - I$, where $T = \sum_i c_i F_{s_i}$ is a convex
combination ($c_i > 0$, $\sum_i c_i = 1$) of Krasnoselskii averages with $s_i \in (0, 1 - \beta)$
of $\beta$-demicontractive mappings $(F_i)$ admitting a common fixed point in $D$ and each having
$F_i - I$ demiclosed at $0$ on $D$. -/
theorem isDemiclosedAtOn_convexComb_sub_id {ι : Type*} [Fintype ι] [Nonempty ι]
    {D : Set H} {β : ℝ} {c s : ι → ℝ} {F : ι → H → H}
    (hF : ∀ i, IsDemicontractiveOn D β (F i)) (hFix : (⋂ i, fixedPointsOn D (F i)).Nonempty)
    (hdemi : ∀ i, IsDemiclosedAtOn D (fun u ↦ F i u - u) 0) (hc_pos : ∀ i, 0 < c i)
    (hc_sum : ∑ i, c i = 1) (hs : ∀ i, s i ∈ Set.Ioo 0 (1 - β)) :
    IsDemiclosedAtOn D (fun u ↦ convexCombKrasnoselskiiAvg c s F u - u) 0 :=
  isDemiclosedAtOn_convexComb_sub_id_of_pos hF hFix hdemi hc_pos hc_sum fun i ↦ (hs i).1

/-- Demiclosedness at $0$ on $D$ for $T - I$, where $T = \sum_i c_i F_{s_i}$ is a convex
combination ($c_i > 0$, $\sum_i c_i = 1$) of Krasnoselskii averages with $s_i \in (0, 1)$ of
quasi-nonexpansive mappings $(F_i)$ admitting a common fixed point in $D$ and each having $F_i - I$
demiclosed at $0$ on $D$. -/
theorem isDemiclosedAtOn_convexComb_sub_id_of_isQuasiNonexpansiveOn {ι : Type*} [Fintype ι]
    [Nonempty ι] {D : Set H} {c s : ι → ℝ} {F : ι → H → H}
    (hF : ∀ i, IsQuasiNonexpansiveOn D (F i)) (hFix : (⋂ i, fixedPointsOn D (F i)).Nonempty)
    (hdemi : ∀ i, IsDemiclosedAtOn D (fun u ↦ F i u - u) 0) (hc_pos : ∀ i, 0 < c i)
    (hc_sum : ∑ i, c i = 1) (hs : ∀ i, s i ∈ Set.Ioo (0 : ℝ) 1) :
    IsDemiclosedAtOn D (fun u ↦ convexCombKrasnoselskiiAvg c s F u - u) 0 :=
  isDemiclosedAtOn_convexComb_sub_id_of_pos (fun i ↦ (hF i).isDemicontractiveOn_zero) hFix hdemi
    hc_pos hc_sum fun i ↦ (hs i).1

/-- Concrete counterexample on $H = \mathbb{R}$, $\iota = \mathrm{Fin}\,2$ showing that common
fixed-point nonemptiness $\bigcap_i \mathrm{Fix}(F_i) \ne \emptyset$ is essential in
$\mathrm{Fix}(\sum_i b_i F_{a_i}) = \bigcap_i \mathrm{Fix}(F_i)$: the constant maps $F_0 = 0$ and
$F_1 = 2$ are quasi-nonexpansive on $\mathbb{R}$, yet for $a_i = b_i = \frac{1}{2}$ one has
$\mathrm{Fix}(T) = \{1\}$ whereas $\bigcap_i \mathrm{Fix}(F_i) = \emptyset$. -/
theorem counterexample_lemma2_5_disjoint_fixedPoints :
    let F : Fin 2 → ℝ → ℝ := ![fun _ ↦ (0 : ℝ), fun _ ↦ (2 : ℝ)]
    let a : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let b : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    (∀ i, IsQuasiNonexpansiveOn Set.univ (F i)) ∧
      (∀ i, b i ∈ Set.Ioo (0 : ℝ) 1) ∧ ∑ i, b i = 1 ∧
      (∀ i, a i ∈ Set.Ioo (0 : ℝ) 1) ∧
      Function.fixedPoints (convexCombKrasnoselskiiAvg b a F) = {1} ∧
      (⋂ i, Function.fixedPoints (F i)) = ∅ ∧
      Function.fixedPoints (convexCombKrasnoselskiiAvg b a F) ≠
        ⋂ i, Function.fixedPoints (F i) := by
  let F : Fin 2 → ℝ → ℝ := ![fun _ ↦ (0 : ℝ), fun _ ↦ (2 : ℝ)]
  let a : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let b : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hF : ∀ i, IsQuasiNonexpansiveOn Set.univ (F i) := by
    rw [Fin.forall_fin_two]
    refine ⟨⟨⟨0, Set.mem_univ 0, rfl⟩, fun x _ p hp ↦ ?_⟩,
      ⟨⟨2, Set.mem_univ 2, rfl⟩, fun x _ p hp ↦ ?_⟩⟩
    · have hp0 : p = 0 := hp.2.symm; subst hp0; simp [F]
    · have hp2 : p = 2 := hp.2.symm; subst hp2; simp [F]
  have hb : ∀ i, b i ∈ Set.Ioo (0 : ℝ) 1 := by rw [Fin.forall_fin_two]; norm_num [b]
  have hb_sum : ∑ i, b i = 1 := by rw [Fin.sum_univ_two]; norm_num [b]
  have ha : ∀ i, a i ∈ Set.Ioo (0 : ℝ) 1 := by rw [Fin.forall_fin_two]; norm_num [a]
  have hfpT : Function.fixedPoints (convexCombKrasnoselskiiAvg b a F) = {1} := by
    ext u
    simp only [Function.mem_fixedPoints, Function.IsFixedPt, convexCombKrasnoselskiiAvg_apply,
      Fin.sum_univ_two, krasnoselskiiAvg_apply, Set.mem_singleton_iff, F, a, b]
    norm_num; constructor <;> intro h <;> linarith
  have hfpInter : (⋂ i, Function.fixedPoints (F i)) = ∅ := by
    ext u
    simp only [Set.mem_iInter, Fin.forall_fin_two, Function.mem_fixedPoints, Function.IsFixedPt,
      Set.mem_empty_iff_false, iff_false, F]
    rintro ⟨h0, h2⟩; norm_num at h0 h2; linarith
  refine ⟨hF, hb, hb_sum, ha, hfpT, hfpInter, ?_⟩
  rw [hfpT, hfpInter]; exact Set.singleton_ne_empty 1

end HilbertFamily

end ConvexCombKrasnoselskii

end Papers.arxiv_2406_15366
