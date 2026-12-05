module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mandala von Westenholz, Martin Atzmueller,
   Tim Römer, "Simplicial complexes in network intrusion profiling", arXiv:2408.09788,
   https://arxiv.org/abs/2408.09788. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09788.DegreeClosenessCentrality
public import Papers.arxiv_2408_09788.EigenvectorCentrality
public import Papers.arxiv_2408_09788.SIModel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.FinCases

/-!
# Simplicial Feature Patterns, Empirical Quality Computations, and Outlook Features

Formalizes Section 5.1 (`\label{section: Building patterns}`, `main.tex:1055–1167`), Section 5.3
(`main.tex:1276–1491`, Tables 1–3), and Section 6 Outlook features (`main.tex:1492–1506`) of
`arXiv:2408.09788` under standard Lean axioms.

## Source correspondence

- `main.tex:1061–1139`: `featureIndicator`, `IsPatternTrue`, `patternSupport`,
  `patternSupportCard`, `vertexDataset`, `IsVertexPatternTrue`, `targetShare`, `baseTargetShare`,
  `paramQuality`, `gainQuality`, `binomialQuality`, `piatetskyShapiroQuality`.
- `main.tex:1279–1287`: `ltThresholdFeature`, `gtThresholdFeature`, `ppDegreeLtFeature`,
  `ppDegreeGtFeature`, `eigenvectorLtFeature`, `eigenvectorGtFeature`, `closenessLtFeature`,
  `closenessGtFeature`.
- Tables 1–3 (`main.tex:1289–1487`): `congressAttackerT1`, `congressNonAttackerT1`,
  `congressTable1PPDeg`, `congressTable1_gainQuality`, `congressTable2Eig`,
  `congressTable2_row0_p5_erratum`, `congressTable2_gainQuality`, `congressTable3Closeness1`,
  `congressTable3Attacker`, `congressTable3_gainQuality`, `congressTable3_table_errata`.
- Section 6 (`main.tex:1498–1505`): `maxVertexFacetDim`,
  `maxVertexFacetDim_eq_maxVertexSimplexDim`, `maxVertexSimplexCentrality`,
  `maxVertexFacetCentrality`, `outlookFacetDimFeature`, `outlookSimplexCentralityFeature`,
  `outlookMaxClosenessFeature`, `outlookMaxEigenvectorFeature`.

## Formalization Notes

- `main.tex:1296` mislabels the attacker-target patterns as $p_3, p_4, p_5$ (reusing $p_3$)
  instead of $p_4, p_5, p_6$ (Table 1 and `main.tex:1351–1353`).
- `main.tex:1350` prints $q_{t_1}^0(p_3) = 9^0 \cdot (5/9 - 13/20) = 17/180$ instead of $-17/180$.
- Table 2 (`main.tex:1375`) row `0` prints $p_5 = 1$ though $c^{(E^2)}(0) = 1.279 \le 2.5$;
  `main.tex:1415` prints $12/17 - 13/20 = 19/340$ whereas Table 2 has $11$ non-attackers among the
  $17$ support vertices, giving $11/17 - 13/20 = -1/340$.
- Table 3 (`main.tex:1440–1463`) prints `attacker?`/`non-attacker?` columns (`14`/`6`) different
  from Tables 1–2 (`7`/`13`) while `main.tex:1481–1482` uses Tables 1–2's partition; printed
  `p_1`/`p_2` columns are swapped relative to `main.tex:1429, 1433`, with `p_1` including rows `9`
  ($0.027$) and `19` ($0.025$). For `c^{C^1} > 0.027` (`12` vertices, `5` Table-1 attackers),
  $q_{t_2}^0 = 1/15$, whereas `main.tex:1482` reports $13^0 \cdot (6/13 - 7/20) = 29/260$
  (matching non-strict $c^{C^1} \ge 0.027$).
- `main.tex:1502–1503` writes "Maximal eigenvector-centrality" alongside $c_\sigma^{C^*}$.
-/

public section

namespace Papers.arxiv_2408_09788

section PatternsTargetsQuality

variable {α I V : Type*} {P : α → Type*}

/-- Binary feature indicator `f_b : I → {0, 1}` (`main.tex:1065–1067`): `1` if `f i = b`, else
`0`. -/
def featureIndicator {P₀ : Type*} (f : I → P₀) [DecidableEq P₀] (b : P₀) (i : I) : ℕ :=
  if f i = b then 1 else 0
/-- Definitional equation for `featureIndicator`. -/
theorem featureIndicator_def {P₀ : Type*} (f : I → P₀) [DecidableEq P₀] (b : P₀) :
    featureIndicator f b = fun i ↦ if f i = b then 1 else 0 := by rfl
/-- Evaluation of `featureIndicator`. -/
@[simp, grind =] theorem featureIndicator_apply {P₀ : Type*} (f : I → P₀) [DecidableEq P₀]
    (b : P₀) (i : I) : featureIndicator f b i = if f i = b then 1 else 0 := by rfl
/-- `featureIndicator f b i = 1 ↔ f i = b`. -/
theorem featureIndicator_eq_one_iff {P₀ : Type*} {f : I → P₀} [DecidableEq P₀] {b : P₀}
    {i : I} : featureIndicator f b i = 1 ↔ f i = b := by simp [featureIndicator_apply]
/-- `featureIndicator f b i = 0 ↔ f i ≠ b`. -/
theorem featureIndicator_eq_zero_iff {P₀ : Type*} {f : I → P₀} [DecidableEq P₀] {b : P₀}
    {i : I} : featureIndicator f b i = 0 ↔ f i ≠ b := by simp [featureIndicator_apply]
/-- `featureIndicator f b i ≤ 1`. -/
theorem featureIndicator_le_one {P₀ : Type*} (f : I → P₀) [DecidableEq P₀] (b : P₀) (i : I) :
    featureIndicator f b i ≤ 1 := by rw [featureIndicator_apply]; split_ifs <;> omega

/-- A pattern `p : Finset (Σ a : α, P a)` is true at `i : I` (`\label{Def: pattern}`,
`main.tex:1087–1090`) when `feat c.1 i = c.2` for every `c ∈ p`. -/
def IsPatternTrue (feat : ∀ a : α, I → P a) (p : Finset (Σ a : α, P a)) (i : I) : Prop :=
  ∀ c ∈ p, feat c.1 i = c.2
/-- Definitional characterization of `IsPatternTrue`. -/
theorem isPatternTrue_def (feat : ∀ a : α, I → P a) (p : Finset (Σ a : α, P a)) (i : I) :
    IsPatternTrue feat p i = (∀ c ∈ p, feat c.1 i = c.2) := by rfl
/-- Characterization of `IsPatternTrue`. -/
@[simp, grind =] theorem isPatternTrue_iff {feat : ∀ a : α, I → P a}
    {p : Finset (Σ a : α, P a)} {i : I} :
    IsPatternTrue feat p i ↔ ∀ c ∈ p, feat c.1 i = c.2 := by rfl
/-- A singleton length-1 pattern `{⟨a, b⟩}` is true at `i` iff `feat a i = b`. -/
theorem isPatternTrue_singleton {feat : ∀ a : α, I → P a} {a : α} {b : P a} {i : I} :
    IsPatternTrue feat {⟨a, b⟩} i ↔ feat a i = b := by simp [isPatternTrue_iff]

/-- Equivalence with `p(i) = {1}` (`main.tex:1089`) for any nonempty pattern `p`. -/
theorem isPatternTrue_iff_image_eq_singleton [∀ a, DecidableEq (P a)]
    {feat : ∀ a : α, I → P a} {p : Finset (Σ a : α, P a)} (hp : p.Nonempty) {i : I} :
    IsPatternTrue feat p i ↔ p.image (fun c ↦ featureIndicator (feat c.1) c.2 i) = {1} := by
  refine ⟨fun h ↦ ?_, fun himg c hc ↦ featureIndicator_eq_one_iff.mp (Finset.mem_singleton.mp
    (himg ▸ Finset.mem_image_of_mem _ hc))⟩
  ext x; simp only [Finset.mem_image, Finset.mem_singleton]
  refine ⟨fun ⟨c, hc, hx⟩ ↦ hx ▸ featureIndicator_eq_one_iff.mpr (h c hc), fun hx ↦ ?_⟩
  obtain ⟨c, hc⟩ := hp; exact ⟨c, hc, hx ▸ featureIndicator_eq_one_iff.mpr (h c hc)⟩

/-- Support `s_p = {i ∈ I | p(i) = {1}}` (`\label{Def: pattern}`, `main.tex:1092`). -/
noncomputable def patternSupport [Fintype I] (feat : ∀ a : α, I → P a)
    (p : Finset (Σ a : α, P a)) : Finset I :=
  let _ := Classical.decPred (IsPatternTrue feat p)
  Finset.univ.filter fun i ↦ IsPatternTrue feat p i
/-- Definitional equation for `patternSupport`. -/
theorem patternSupport_def [Fintype I] (feat : ∀ a : α, I → P a) (p : Finset (Σ a : α, P a)) :
    patternSupport feat p =
      let _ := Classical.decPred (IsPatternTrue feat p)
      Finset.univ.filter fun i ↦ IsPatternTrue feat p i := by rfl
/-- Membership characterization for `patternSupport`. -/
@[simp, grind =] theorem mem_patternSupport_iff [Fintype I] {feat : ∀ a : α, I → P a}
    {p : Finset (Σ a : α, P a)} {i : I} : i ∈ patternSupport feat p ↔ IsPatternTrue feat p i := by
  classical
  rw [patternSupport_def, Finset.mem_filter]; simp
/-- Equivalence with `Finset.univ.filter` for any decidable predicate instance. -/
theorem patternSupport_eq_filter [Fintype I] (feat : ∀ a : α, I → P a)
    (p : Finset (Σ a : α, P a)) [DecidablePred (IsPatternTrue feat p)] :
    patternSupport feat p = Finset.univ.filter (IsPatternTrue feat p) := by ext i; simp

/-- Support size `i_p = |s_p|` (`\label{Def: pattern}`, `main.tex:1093`). -/
noncomputable def patternSupportCard [Fintype I] (feat : ∀ a : α, I → P a)
    (p : Finset (Σ a : α, P a)) : ℕ := (patternSupport feat p).card
/-- Definitional equation for `patternSupportCard`. -/
theorem patternSupportCard_def [Fintype I] (feat : ∀ a : α, I → P a)
    (p : Finset (Σ a : α, P a)) : patternSupportCard feat p = (patternSupport feat p).card := by
  rfl

/-- Dataset `D(v) = (i, F(i))` associated with vertex `v` (`main.tex:1070–1072`). -/
def vertexDataset (indiv : V → I) (feat : ∀ a : α, I → P a) (v : V) :
    I × (∀ a : α, P a) := (indiv v, fun a ↦ feat a (indiv v))
/-- Definitional equation for `vertexDataset`. -/
theorem vertexDataset_def (indiv : V → I) (feat : ∀ a : α, I → P a) (v : V) :
    vertexDataset indiv feat v = (indiv v, fun a ↦ feat a (indiv v)) := by rfl
/-- First component of `vertexDataset`. -/
@[simp] theorem vertexDataset_fst (indiv : V → I) (feat : ∀ a : α, I → P a) (v : V) :
    (vertexDataset indiv feat v).1 = indiv v := by rw [vertexDataset_def]
/-- Second component of `vertexDataset` at feature `a`. -/
@[simp] theorem vertexDataset_snd (indiv : V → I) (feat : ∀ a : α, I → P a) (v : V) (a : α) :
    (vertexDataset indiv feat v).2 a = feat a (indiv v) := by rw [vertexDataset_def]

/-- Pattern truth at a vertex `v` via the first component of `D(v)` (`main.tex:1099`). -/
def IsVertexPatternTrue (indiv : V → I) (feat : ∀ a : α, I → P a)
    (p : Finset (Σ a : α, P a)) (v : V) : Prop :=
  IsPatternTrue feat p (vertexDataset indiv feat v).1
/-- Definitional equation for `IsVertexPatternTrue`. -/
theorem isVertexPatternTrue_def (indiv : V → I) (feat : ∀ a : α, I → P a)
    (p : Finset (Σ a : α, P a)) (v : V) : IsVertexPatternTrue indiv feat p v =
      IsPatternTrue feat p (vertexDataset indiv feat v).1 := by rfl
/-- Characterization of `IsVertexPatternTrue`. -/
@[simp, grind =] theorem isVertexPatternTrue_iff {indiv : V → I} {feat : ∀ a : α, I → P a}
    {p : Finset (Σ a : α, P a)} {v : V} :
    IsVertexPatternTrue indiv feat p v ↔ IsPatternTrue feat p (indiv v) := by
  rw [isVertexPatternTrue_def, vertexDataset_fst]

private lemma card_div_le_one_of_le {m n : ℕ} (h : m ≤ n) : (m : ℝ) / (n : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp [Nat.eq_zero_of_le_zero h]
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]; exact_mod_cast h

/-- Target share `t_p = |{i ∈ s_p | t i = true}| / i_p` (`main.tex:1111–1116`). -/
noncomputable def targetShare [Fintype I] (feat : ∀ a : α, I → P a)
    (p : Finset (Σ a : α, P a)) (t : I → Bool) : ℝ :=
  (((patternSupport feat p).filter fun i ↦ t i = true).card : ℝ) /
    (patternSupportCard feat p : ℝ)
/-- Definitional equation for `targetShare`. -/
theorem targetShare_def [Fintype I] (feat : ∀ a : α, I → P a)
    (p : Finset (Σ a : α, P a)) (t : I → Bool) : targetShare feat p t =
      (((patternSupport feat p).filter fun i ↦ t i = true).card : ℝ) /
        (patternSupportCard feat p : ℝ) := by rfl
/-- Equivalent `Finset.univ` filter form of `targetShare` (`main.tex:1115`). -/
theorem targetShare_eq_univ_filter [Fintype I] (feat : ∀ a : α, I → P a)
    (p : Finset (Σ a : α, P a)) (t : I → Bool)
    [DecidablePred (fun i : I ↦ IsPatternTrue feat p i ∧ t i = true)] : targetShare feat p t =
      ((Finset.univ.filter fun i : I ↦ IsPatternTrue feat p i ∧ t i = true).card : ℝ) /
        (patternSupportCard feat p : ℝ) := by
  have hcard : ((patternSupport feat p).filter fun i ↦ t i = true).card =
      (Finset.univ.filter fun i ↦ IsPatternTrue feat p i ∧ t i = true).card := by
    congr 1; ext i; simp [and_comm]
  rw [targetShare_def, hcard]
/-- `0 ≤ targetShare feat p t`. -/
theorem targetShare_nonneg [Fintype I] (feat : ∀ a : α, I → P a)
    (p : Finset (Σ a : α, P a)) (t : I → Bool) : 0 ≤ targetShare feat p t := by
  rw [targetShare_def]; positivity
/-- `targetShare feat p t ≤ 1`. -/
theorem targetShare_le_one [Fintype I] (feat : ∀ a : α, I → P a)
    (p : Finset (Σ a : α, P a)) (t : I → Bool) : targetShare feat p t ≤ 1 := by
  rw [targetShare_def, patternSupportCard_def]
  exact card_div_le_one_of_le (Finset.card_filter_le _ _)

/-- Base target share `t_0 = |{i ∈ I | t i = true}| / |I|` (`main.tex:1125`). -/
noncomputable def baseTargetShare [Fintype I] (t : I → Bool) : ℝ :=
  ((Finset.univ.filter fun i ↦ t i = true).card : ℝ) / (Fintype.card I : ℝ)
/-- Definitional equation for `baseTargetShare`. -/
theorem baseTargetShare_def [Fintype I] (t : I → Bool) : baseTargetShare t =
    ((Finset.univ.filter fun i ↦ t i = true).card : ℝ) / (Fintype.card I : ℝ) := by rfl
/-- `0 ≤ baseTargetShare t`. -/
theorem baseTargetShare_nonneg [Fintype I] (t : I → Bool) : 0 ≤ baseTargetShare t := by
  rw [baseTargetShare_def]; positivity
/-- `baseTargetShare t ≤ 1`. -/
theorem baseTargetShare_le_one [Fintype I] (t : I → Bool) : baseTargetShare t ≤ 1 := by
  rw [baseTargetShare_def]
  exact card_div_le_one_of_le ((Finset.card_filter_le _ _).trans_eq Finset.card_univ)

/-- Parametric quality function `q_t^a(p) = (i_p)^a * (t_p - t_0)` (`main.tex:1128`). -/
noncomputable def paramQuality [Fintype I] (feat : ∀ a : α, I → P a)
    (p : Finset (Σ a : α, P a)) (t : I → Bool) (a : ℝ) : ℝ :=
  (patternSupportCard feat p : ℝ) ^ a * (targetShare feat p t - baseTargetShare t)
/-- Definitional equation for `paramQuality`. -/
theorem paramQuality_def [Fintype I] (feat : ∀ a : α, I → P a)
    (p : Finset (Σ a : α, P a)) (t : I → Bool) (a : ℝ) : paramQuality feat p t a =
      (patternSupportCard feat p : ℝ) ^ a * (targetShare feat p t - baseTargetShare t) := by rfl
/-- Gain quality function `q_t^0` (`main.tex:1133`). -/
noncomputable def gainQuality [Fintype I] (feat : ∀ a : α, I → P a)
    (p : Finset (Σ a : α, P a)) (t : I → Bool) : ℝ := paramQuality feat p t 0
/-- Definitional equation for `gainQuality`. -/
theorem gainQuality_def [Fintype I] (feat : ∀ a : α, I → P a)
    (p : Finset (Σ a : α, P a)) (t : I → Bool) :
    gainQuality feat p t = paramQuality feat p t 0 := by rfl
/-- Binomial test quality function `q_t^{0.5}` (`main.tex:1134`). -/
noncomputable def binomialQuality [Fintype I] (feat : ∀ a : α, I → P a)
    (p : Finset (Σ a : α, P a)) (t : I → Bool) : ℝ := paramQuality feat p t (1 / 2)
/-- Definitional equation for `binomialQuality`. -/
theorem binomialQuality_def [Fintype I] (feat : ∀ a : α, I → P a)
    (p : Finset (Σ a : α, P a)) (t : I → Bool) :
    binomialQuality feat p t = paramQuality feat p t (1 / 2) := by rfl
/-- Piatetsky-Shapiro quality function `q_t^1` (`main.tex:1135`). -/
noncomputable def piatetskyShapiroQuality [Fintype I] (feat : ∀ a : α, I → P a)
    (p : Finset (Σ a : α, P a)) (t : I → Bool) : ℝ := paramQuality feat p t 1
/-- Definitional equation for `piatetskyShapiroQuality`. -/
theorem piatetskyShapiroQuality_def [Fintype I] (feat : ∀ a : α, I → P a)
    (p : Finset (Σ a : α, P a)) (t : I → Bool) :
    piatetskyShapiroQuality feat p t = paramQuality feat p t 1 := by rfl
/-- Simplified formula `gainQuality feat p t = targetShare feat p t - baseTargetShare t`. -/
theorem gainQuality_eq [Fintype I] (feat : ∀ a : α, I → P a)
    (p : Finset (Σ a : α, P a)) (t : I → Bool) :
    gainQuality feat p t = targetShare feat p t - baseTargetShare t := by
  rw [gainQuality_def, paramQuality_def, Real.rpow_zero, one_mul]
/-- Simplified formula `binomialQuality feat p t = √i_p * (t_p - t_0)`. -/
theorem binomialQuality_eq [Fintype I] (feat : ∀ a : α, I → P a)
    (p : Finset (Σ a : α, P a)) (t : I → Bool) : binomialQuality feat p t =
      Real.sqrt (patternSupportCard feat p) * (targetShare feat p t - baseTargetShare t) := by
  rw [binomialQuality_def, paramQuality_def, Real.sqrt_eq_rpow, one_div]
/-- Simplified formula `piatetskyShapiroQuality feat p t = i_p * (t_p - t_0)`. -/
theorem piatetskyShapiroQuality_eq [Fintype I] (feat : ∀ a : α, I → P a)
    (p : Finset (Σ a : α, P a)) (t : I → Bool) : piatetskyShapiroQuality feat p t =
      (patternSupportCard feat p : ℝ) * (targetShare feat p t - baseTargetShare t) := by
  rw [piatetskyShapiroQuality_def, paramQuality_def, Real.rpow_one]

private lemma gainQuality_bool_of_cards [Fintype I] {feat : α → I → Bool} {a : α}
    {t : I → Bool} (num den base : ℕ) {q : ℝ}
    (h1 : (Finset.univ.filter fun i ↦ feat a i = true ∧ t i = true).card = num)
    (h2 : (Finset.univ.filter fun i ↦ feat a i = true).card = den)
    (h3 : (Finset.univ.filter fun i ↦ t i = true).card = base)
    (hq : (num : ℝ) / (den : ℝ) - (base : ℝ) / (Fintype.card I : ℝ) = q) :
    gainQuality (P := fun _ ↦ Bool) feat {⟨a, true⟩} t = q := by
  rw [gainQuality_eq, targetShare_def, baseTargetShare_def, patternSupportCard_def]
  have hnum : ((patternSupport (P := fun _ ↦ Bool) feat {⟨a, true⟩}).filter
      fun i ↦ t i = true).card = num := by rw [← h1]; congr 1; ext i; simp
  have hden : (patternSupport (P := fun _ ↦ Bool) feat {⟨a, true⟩}).card = den := by
    rw [← h2]; congr 1; ext i; simp
  rw [hnum, hden, h3, hq]

end PatternsTargetsQuality

section CentralityThresholdFeatures

variable {V : Type*}

/-- Upper-threshold boolean feature `1(c v < k)` (`main.tex:1283–1285`). -/
noncomputable def ltThresholdFeature (c : V → ℝ) (k : ℝ) (v : V) : Bool :=
  let _ := Classical.decPred (fun v : V ↦ c v < k); decide (c v < k)
/-- Definitional equation for `ltThresholdFeature`. -/
theorem ltThresholdFeature_def (c : V → ℝ) (k : ℝ) : ltThresholdFeature c k =
    let _ := Classical.decPred (fun v : V ↦ c v < k); fun v ↦ decide (c v < k) := by rfl
/-- Characterization of `ltThresholdFeature c k v = true`. -/
@[simp, grind =] theorem ltThresholdFeature_eq_true_iff {c : V → ℝ} {k : ℝ} {v : V} :
    ltThresholdFeature c k v = true ↔ c v < k := by
  rw [ltThresholdFeature]; exact decide_eq_true_iff
/-- Characterization of `ltThresholdFeature c k v = false`. -/
@[simp] theorem ltThresholdFeature_eq_false_iff {c : V → ℝ} {k : ℝ} {v : V} :
    ltThresholdFeature c k v = false ↔ k ≤ c v := by
  rw [Bool.eq_false_iff, ne_eq, ltThresholdFeature_eq_true_iff, not_lt]

/-- Lower-threshold boolean feature `1(c v > l)` (`main.tex:1283–1285`). -/
noncomputable def gtThresholdFeature (c : V → ℝ) (l : ℝ) (v : V) : Bool :=
  let _ := Classical.decPred (fun v : V ↦ l < c v); decide (l < c v)
/-- Definitional equation for `gtThresholdFeature`. -/
theorem gtThresholdFeature_def (c : V → ℝ) (l : ℝ) : gtThresholdFeature c l =
    let _ := Classical.decPred (fun v : V ↦ l < c v); fun v ↦ decide (l < c v) := by rfl
/-- Characterization of `gtThresholdFeature c l v = true`. -/
@[simp, grind =] theorem gtThresholdFeature_eq_true_iff {c : V → ℝ} {l : ℝ} {v : V} :
    gtThresholdFeature c l v = true ↔ l < c v := by
  rw [gtThresholdFeature]; exact decide_eq_true_iff
/-- Characterization of `gtThresholdFeature c l v = false`. -/
@[simp] theorem gtThresholdFeature_eq_false_iff {c : V → ℝ} {l : ℝ} {v : V} :
    gtThresholdFeature c l v = false ↔ c v ≤ l := by
  rw [Bool.eq_false_iff, ne_eq, gtThresholdFeature_eq_true_iff, not_lt]

/-- Threshold feature `1(c_v^{D^{(p,p)}} < k)` (`main.tex:1283`). -/
noncomputable def ppDegreeLtFeature (Δ : AbstractSimplicialComplex V) (p : ℕ) (k : ℝ) :
    V → Bool := ltThresholdFeature (fun v ↦ (ppDegreeCentrality Δ p v : ℝ)) k
/-- Definitional equation for `ppDegreeLtFeature`. -/
theorem ppDegreeLtFeature_def (Δ : AbstractSimplicialComplex V) (p : ℕ) (k : ℝ) :
    ppDegreeLtFeature Δ p k =
      ltThresholdFeature (fun v ↦ (ppDegreeCentrality Δ p v : ℝ)) k := by rfl
/-- Characterization of `ppDegreeLtFeature`. -/
@[simp, grind =] theorem ppDegreeLtFeature_eq_true_iff {Δ : AbstractSimplicialComplex V}
    {p : ℕ} {k : ℝ} {v : V} :
    ppDegreeLtFeature Δ p k v = true ↔ (ppDegreeCentrality Δ p v : ℝ) < k := by
  rw [ppDegreeLtFeature_def, ltThresholdFeature_eq_true_iff]

/-- Threshold feature `1(c_v^{D^{(p,p)}} > l)` (`main.tex:1283`). -/
noncomputable def ppDegreeGtFeature (Δ : AbstractSimplicialComplex V) (p : ℕ) (l : ℝ) :
    V → Bool := gtThresholdFeature (fun v ↦ (ppDegreeCentrality Δ p v : ℝ)) l
/-- Definitional equation for `ppDegreeGtFeature`. -/
theorem ppDegreeGtFeature_def (Δ : AbstractSimplicialComplex V) (p : ℕ) (l : ℝ) :
    ppDegreeGtFeature Δ p l =
      gtThresholdFeature (fun v ↦ (ppDegreeCentrality Δ p v : ℝ)) l := by rfl
/-- Characterization of `ppDegreeGtFeature`. -/
@[simp, grind =] theorem ppDegreeGtFeature_eq_true_iff {Δ : AbstractSimplicialComplex V}
    {p : ℕ} {l : ℝ} {v : V} :
    ppDegreeGtFeature Δ p l v = true ↔ l < (ppDegreeCentrality Δ p v : ℝ) := by
  rw [ppDegreeGtFeature_def, gtThresholdFeature_eq_true_iff]

/-- Threshold feature `1(c_v^{E^p} < k)` (`main.tex:1284`). -/
noncomputable def eigenvectorLtFeature [Fintype V] (Δ : AbstractSimplicialComplex V) (p : ℕ)
    (k : ℝ) : V → Bool := ltThresholdFeature (eigenvectorCentrality Δ p) k
/-- Definitional equation for `eigenvectorLtFeature`. -/
theorem eigenvectorLtFeature_def [Fintype V] (Δ : AbstractSimplicialComplex V) (p : ℕ) (k : ℝ) :
    eigenvectorLtFeature Δ p k = ltThresholdFeature (eigenvectorCentrality Δ p) k := by rfl
/-- Characterization of `eigenvectorLtFeature`. -/
@[simp, grind =] theorem eigenvectorLtFeature_eq_true_iff [Fintype V]
    {Δ : AbstractSimplicialComplex V} {p : ℕ} {k : ℝ} {v : V} :
    eigenvectorLtFeature Δ p k v = true ↔ eigenvectorCentrality Δ p v < k := by
  rw [eigenvectorLtFeature_def, ltThresholdFeature_eq_true_iff]

/-- Threshold feature `1(c_v^{E^p} > l)` (`main.tex:1284`). -/
noncomputable def eigenvectorGtFeature [Fintype V] (Δ : AbstractSimplicialComplex V) (p : ℕ)
    (l : ℝ) : V → Bool := gtThresholdFeature (eigenvectorCentrality Δ p) l
/-- Definitional equation for `eigenvectorGtFeature`. -/
theorem eigenvectorGtFeature_def [Fintype V] (Δ : AbstractSimplicialComplex V) (p : ℕ) (l : ℝ) :
    eigenvectorGtFeature Δ p l = gtThresholdFeature (eigenvectorCentrality Δ p) l := by rfl
/-- Characterization of `eigenvectorGtFeature`. -/
@[simp, grind =] theorem eigenvectorGtFeature_eq_true_iff [Fintype V]
    {Δ : AbstractSimplicialComplex V} {p : ℕ} {l : ℝ} {v : V} :
    eigenvectorGtFeature Δ p l v = true ↔ l < eigenvectorCentrality Δ p v := by
  rw [eigenvectorGtFeature_def, gtThresholdFeature_eq_true_iff]

/-- Threshold feature `1(c_v^{C^p} < k)` (`main.tex:1285`). -/
noncomputable def closenessLtFeature [Finite V] (Δ : AbstractSimplicialComplex V) (p : ℕ)
    (k : ℝ) : V → Bool := ltThresholdFeature (closenessCentrality Δ p) k
/-- Definitional equation for `closenessLtFeature`. -/
theorem closenessLtFeature_def [Finite V] (Δ : AbstractSimplicialComplex V) (p : ℕ) (k : ℝ) :
    closenessLtFeature Δ p k = ltThresholdFeature (closenessCentrality Δ p) k := by rfl
/-- Characterization of `closenessLtFeature`. -/
@[simp, grind =] theorem closenessLtFeature_eq_true_iff [Finite V]
    {Δ : AbstractSimplicialComplex V} {p : ℕ} {k : ℝ} {v : V} :
    closenessLtFeature Δ p k v = true ↔ closenessCentrality Δ p v < k := by
  rw [closenessLtFeature_def, ltThresholdFeature_eq_true_iff]

/-- Threshold feature `1(c_v^{C^p} > l)` (`main.tex:1285`). -/
noncomputable def closenessGtFeature [Finite V] (Δ : AbstractSimplicialComplex V) (p : ℕ)
    (l : ℝ) : V → Bool := gtThresholdFeature (closenessCentrality Δ p) l
/-- Definitional equation for `closenessGtFeature`. -/
theorem closenessGtFeature_def [Finite V] (Δ : AbstractSimplicialComplex V) (p : ℕ) (l : ℝ) :
    closenessGtFeature Δ p l = gtThresholdFeature (closenessCentrality Δ p) l := by rfl
/-- Characterization of `closenessGtFeature`. -/
@[simp, grind =] theorem closenessGtFeature_eq_true_iff [Finite V]
    {Δ : AbstractSimplicialComplex V} {p : ℕ} {l : ℝ} {v : V} :
    closenessGtFeature Δ p l v = true ↔ l < closenessCentrality Δ p v := by
  rw [closenessGtFeature_def, gtThresholdFeature_eq_true_iff]

end CentralityThresholdFeatures

section CongressTables

private lemma ltThresholdFeature_natCast {V₀ : Type*} (f : V₀ → ℕ) (k : ℕ) (v : V₀) :
    ltThresholdFeature (fun x ↦ (f x : ℝ)) (k : ℝ) v = decide (f v < k) := by
  apply Bool.eq_iff_iff.mpr; rw [ltThresholdFeature_eq_true_iff, decide_eq_true_iff, Nat.cast_lt]

private lemma gtThresholdFeature_natCast {V₀ : Type*} (f : V₀ → ℕ) (l : ℕ) (v : V₀) :
    gtThresholdFeature (fun x ↦ (f x : ℝ)) (l : ℝ) v = decide (l < f v) := by
  apply Bool.eq_iff_iff.mpr; rw [gtThresholdFeature_eq_true_iff, decide_eq_true_iff, Nat.cast_lt]

private lemma ltThresholdFeature_milli {V₀ : Type*} {f : V₀ → ℕ} {k : ℕ} {r : ℝ}
    (hr : r = (k : ℝ) / 1000) (v : V₀) :
    ltThresholdFeature (fun x ↦ (f x : ℝ) / 1000) r v = decide (f v < k) := by
  subst hr; apply Bool.eq_iff_iff.mpr; rw [ltThresholdFeature_eq_true_iff, decide_eq_true_iff,
    div_lt_div_iff_of_pos_right (by norm_num), Nat.cast_lt]

private lemma gtThresholdFeature_milli {V₀ : Type*} {f : V₀ → ℕ} {l : ℕ} {r : ℝ}
    (hr : r = (l : ℝ) / 1000) (v : V₀) :
    gtThresholdFeature (fun x ↦ (f x : ℝ) / 1000) r v = decide (l < f v) := by
  subst hr; apply Bool.eq_iff_iff.mpr; rw [gtThresholdFeature_eq_true_iff, decide_eq_true_iff,
    div_lt_div_iff_of_pos_right (by norm_num), Nat.cast_lt]

/-- Attacker target `t_2` from Tables 1 and 2 (`main.tex:1310–1330`, `1375–1395`). -/
def congressAttackerT1 (v : Fin 20) : Bool :=
  match v.val with | 4 | 9 | 12 | 14 | 15 | 17 | 18 => true | _ => false

/-- Non-attacker target `t_1` from Tables 1 and 2 (`main.tex:1310–1330`, `1375–1395`). -/
def congressNonAttackerT1 (v : Fin 20) : Bool := !congressAttackerT1 v

/-- The Table 1–2 dataset has `congressPopulation = 20` vertices and `7` attackers, exceeding
`congressStartSize = 4` (`\label{Alg: construct data}`, `main.tex:1258`, `1310–1330`). -/
theorem congressAttackerT1_card : Fintype.card (Fin 20) = congressPopulation ∧
    congressStartSize ≤ (Finset.univ.filter fun v : Fin 20 ↦ congressAttackerT1 v = true).card ∧
    (Finset.univ.filter fun v : Fin 20 ↦ congressAttackerT1 v = true).card = 7 := by
  rw [congressPopulation_def, congressStartSize_def]; decide

/-- Base target share `t_0(t_1) = 13 / 20` for `congressNonAttackerT1`. -/
theorem baseTargetShare_congressNonAttackerT1 :
    baseTargetShare congressNonAttackerT1 = 13 / 20 := by
  rw [baseTargetShare_def, Fintype.card_fin,
    show (Finset.univ.filter fun v : Fin 20 ↦ congressNonAttackerT1 v = true).card = 13 by decide]
  norm_num

/-- Base target share `t_0(t_2) = 7 / 20` for `congressAttackerT1`. -/
theorem baseTargetShare_congressAttackerT1 : baseTargetShare congressAttackerT1 = 7 / 20 := by
  rw [baseTargetShare_def, Fintype.card_fin,
    show (Finset.univ.filter fun v : Fin 20 ↦ congressAttackerT1 v = true).card = 7 by decide]
  norm_num

/-- `(p, p)`-degree centrality values `c^{D^{(p,p)}}` (`p = 1..4` indexed by `Fin 4`) from Table 1
(`main.tex:1310–1330`). -/
def congressTable1PPDeg (v : Fin 20) : Fin 4 → ℕ := match v.val with
  | 0 => ![6, 5, 1, 0]   | 1 => ![3, 2, 0, 0]   | 2 => ![3, 1, 0, 0]   | 3 => ![5, 6, 2, 0]
  | 4 => ![6, 5, 0, 0]   | 5 => ![2, 1, 0, 0]   | 6 => ![1, 0, 0, 0]   | 7 => ![5, 7, 3, 0]
  | 8 => ![8, 12, 6, 0]  | 9 => ![6, 3, 0, 0]   | 10 => ![2, 0, 0, 0]  | 11 => ![8, 9, 3, 0]
  | 12 => ![6, 8, 2, 0]  | 13 => ![10, 14, 6, 0] | 14 => ![4, 2, 0, 0] | 15 => ![6, 6, 2, 0]
  | 16 => ![4, 4, 1, 0]  | 17 => ![12, 21, 8, 0] | 18 => ![5, 3, 0, 0] | _ => ![4, 5, 2, 0]

/-- Threshold features `p_1..p_6` for Table 1 (`main.tex:1290–1300`). -/
noncomputable def congressTable1Features (j : Fin 6) : Fin 20 → Bool := match j.val with
  | 0 => ltThresholdFeature (fun v ↦ (congressTable1PPDeg v 0 : ℝ)) (4 : ℕ)
  | 1 => ltThresholdFeature (fun v ↦ (congressTable1PPDeg v 1 : ℝ)) (2 : ℕ)
  | 2 => ltThresholdFeature (fun v ↦ (congressTable1PPDeg v 2 : ℝ)) (1 : ℕ)
  | 3 => gtThresholdFeature (fun v ↦ (congressTable1PPDeg v 0 : ℝ)) (5 : ℕ)
  | 4 => gtThresholdFeature (fun v ↦ (congressTable1PPDeg v 1 : ℝ)) (14 : ℕ)
  | _ => gtThresholdFeature (fun v ↦ (congressTable1PPDeg v 2 : ℝ)) (7 : ℕ)

private def table1FeaturesB (j : Fin 6) (v : Fin 20) : Bool := match j.val with
  | 0 => decide (congressTable1PPDeg v 0 < 4) | 1 => decide (congressTable1PPDeg v 1 < 2)
  | 2 => decide (congressTable1PPDeg v 2 < 1) | 3 => decide (5 < congressTable1PPDeg v 0)
  | 4 => decide (14 < congressTable1PPDeg v 1) | _ => decide (7 < congressTable1PPDeg v 2)

private lemma congressTable1Features_eq (j : Fin 6) :
    congressTable1Features j = table1FeaturesB j := by
  ext v; fin_cases j <;> dsimp only [congressTable1Features, table1FeaturesB] <;>
    first | exact ltThresholdFeature_natCast _ _ v | exact gtThresholdFeature_natCast _ _ v

/-- Printed `p_1..p_6` indicator columns of Table 1 (`main.tex:1310–1330`). -/
def congressTable1PrintedCols (v : Fin 20) (j : Fin 6) : Bool := match j.val with
  | 0 => decide (v.val ∈ [1, 2, 5, 6, 10])    | 1 => decide (v.val ∈ [2, 5, 6, 10])
  | 2 => decide (v.val ∈ [1, 2, 4, 5, 6, 9, 10, 14, 18])
  | 3 => decide (v.val ∈ [0, 4, 8, 9, 11, 12, 13, 15, 17])
  | 4 => decide (v.val = 17)                  | _ => decide (v.val = 17)

/-- Every entry of Table 1's `p_1..p_6` columns (`main.tex:1310–1330`) agrees with
`congressTable1Features`. -/
theorem congressTable1_matches_printed :
    ∀ j : Fin 6, ∀ v : Fin 20, congressTable1Features j v = congressTable1PrintedCols v j := by
  intro j v; rw [congressTable1Features_eq]; revert j v; decide

/-- Exact `gainQuality` values for Table 1 (`main.tex:1348–1353`), recording `-17/180` for `p_3`
in place of the printed `17/180` (`main.tex:1350`). -/
theorem congressTable1_gainQuality :
    gainQuality (P := fun _ ↦ Bool) congressTable1Features {⟨0, true⟩} congressNonAttackerT1 =
        7 / 20 ∧
      gainQuality (P := fun _ ↦ Bool) congressTable1Features {⟨1, true⟩} congressNonAttackerT1 =
        7 / 20 ∧
      gainQuality (P := fun _ ↦ Bool) congressTable1Features {⟨2, true⟩} congressNonAttackerT1 =
        -17 / 180 ∧
      gainQuality (P := fun _ ↦ Bool) congressTable1Features {⟨3, true⟩} congressAttackerT1 =
        37 / 180 ∧
      gainQuality (P := fun _ ↦ Bool) congressTable1Features {⟨4, true⟩} congressAttackerT1 =
        13 / 20 ∧
      gainQuality (P := fun _ ↦ Bool) congressTable1Features {⟨5, true⟩} congressAttackerT1 =
        13 / 20 := by
  rw [show congressTable1Features = table1FeaturesB from funext congressTable1Features_eq]
  exact ⟨
    gainQuality_bool_of_cards 5 5 13 (by decide) (by decide) (by decide) (by simp; norm_num),
    gainQuality_bool_of_cards 4 4 13 (by decide) (by decide) (by decide) (by simp; norm_num),
    gainQuality_bool_of_cards 5 9 13 (by decide) (by decide) (by decide) (by simp; norm_num),
    gainQuality_bool_of_cards 5 9 7 (by decide) (by decide) (by decide) (by simp; norm_num),
    gainQuality_bool_of_cards 1 1 7 (by decide) (by decide) (by decide) (by simp; norm_num),
    gainQuality_bool_of_cards 1 1 7 (by decide) (by decide) (by decide) (by simp; norm_num)⟩

private def congressTable2EigMilli (v : Fin 20) : Fin 4 → ℕ := match v.val with
  | 0 => ![1421, 1279, 913, 0]  | 1 => ![962, 973, 0, 0]     | 2 => ![663, 122, 0, 0]
  | 3 => ![1384, 1430, 1338, 0] | 4 => ![1442, 1455, 0, 0]   | 5 => ![648, 661, 0, 0]
  | 6 => ![298, 0, 0, 0]        | 7 => ![1564, 1617, 1760, 0] | 8 => ![1935, 1962, 2134, 0]
  | 9 => ![908, 384, 0, 0]      | 10 => ![421, 0, 0, 0]      | 11 => ![1828, 1803, 1564, 0]
  | 12 => ![1643, 1640, 1299, 0] | 13 => ![2380, 2336, 2293, 0] | 14 => ![772, 617, 0, 0]
  | 15 => ![1601, 1514, 1475, 0] | 16 => ![1321, 1362, 1238, 0] | 17 => ![2816, 2772, 2565, 0]
  | 18 => ![1014, 384, 0, 0]    | _ => ![1187, 1244, 1381, 0]

/-- `p`-eigenvector centrality values `c^{(E^p)}` (`p = 1..4` indexed by `Fin 4`) from Table 2
(`main.tex:1375–1395`). -/
noncomputable def congressTable2Eig (v : Fin 20) (p : Fin 4) : ℝ :=
  (congressTable2EigMilli v p : ℝ) / 1000

/-- Threshold features `p_1..p_6` for Table 2 (`main.tex:1362–1366`). -/
noncomputable def congressTable2Features (j : Fin 6) : Fin 20 → Bool := match j.val with
  | 0 => ltThresholdFeature (fun v ↦ congressTable2Eig v 0) (0.5 : ℝ)
  | 1 => ltThresholdFeature (fun v ↦ congressTable2Eig v 1) (0.2 : ℝ)
  | 2 => ltThresholdFeature (fun v ↦ congressTable2Eig v 2) (2 : ℝ)
  | 3 => gtThresholdFeature (fun v ↦ congressTable2Eig v 0) (2.5 : ℝ)
  | 4 => gtThresholdFeature (fun v ↦ congressTable2Eig v 1) (2.5 : ℝ)
  | _ => gtThresholdFeature (fun v ↦ congressTable2Eig v 2) (2.5 : ℝ)

private def table2FeaturesB (j : Fin 6) (v : Fin 20) : Bool := match j.val with
  | 0 => decide (congressTable2EigMilli v 0 < 500)
  | 1 => decide (congressTable2EigMilli v 1 < 200)
  | 2 => decide (congressTable2EigMilli v 2 < 2000)
  | 3 => decide (2500 < congressTable2EigMilli v 0)
  | 4 => decide (2500 < congressTable2EigMilli v 1)
  | _ => decide (2500 < congressTable2EigMilli v 2)

private lemma congressTable2Features_eq (j : Fin 6) :
    congressTable2Features j = table2FeaturesB j := by
  ext v
  fin_cases j <;> dsimp only [congressTable2Features, table2FeaturesB, congressTable2Eig] <;>
    first | exact ltThresholdFeature_milli (by norm_num) v
          | exact gtThresholdFeature_milli (by norm_num) v

/-- Printed `p_1..p_6` indicator columns of Table 2 (`main.tex:1375–1395`). -/
def congressTable2PrintedCols (v : Fin 20) (j : Fin 6) : Bool := match j.val with
  | 0 => decide (v.val ∈ [6, 10])    | 1 => decide (v.val ∈ [2, 6, 10])
  | 2 => decide (v.val ∉ [8, 13, 17]) | 3 => decide (v.val = 17)
  | 4 => decide (v.val ∈ [0, 17])    | _ => decide (v.val = 17)

/-- Row `0`, column `p_5` in Table 2 (`main.tex:1375`) is printed as `1` even though
`c^{(E^2)}(0) = 1.279 ≤ 2.5`; all other entries match `congressTable2Features`. -/
theorem congressTable2_row0_p5_erratum : congressTable2Eig 0 1 = 1279 / 1000 ∧
    congressTable2Features 4 0 = false ∧ congressTable2PrintedCols 0 4 = true ∧
    ∀ j : Fin 6, ∀ v : Fin 20, ¬ (j = 4 ∧ v = 0) →
      congressTable2Features j v = congressTable2PrintedCols v j := by
  refine ⟨by norm_num [congressTable2Eig, congressTable2EigMilli], ?_, by decide, ?_⟩
  · rw [congressTable2Features_eq]; decide
  · intro j v hjv; rw [congressTable2Features_eq]; revert j v hjv; decide

/-- Exact `gainQuality` values for Table 2 (`main.tex:1413–1418`), recording `-1/340`
(`11/17 - 13/20`) for `p_3` in place of `19/340` (`12/17 - 13/20`) at `main.tex:1415`. -/
theorem congressTable2_gainQuality :
    gainQuality (P := fun _ ↦ Bool) congressTable2Features {⟨0, true⟩} congressNonAttackerT1 =
        7 / 20 ∧
      gainQuality (P := fun _ ↦ Bool) congressTable2Features {⟨1, true⟩} congressNonAttackerT1 =
        7 / 20 ∧
      gainQuality (P := fun _ ↦ Bool) congressTable2Features {⟨2, true⟩} congressNonAttackerT1 =
        -1 / 340 ∧
      gainQuality (P := fun _ ↦ Bool) congressTable2Features {⟨3, true⟩} congressAttackerT1 =
        13 / 20 ∧
      gainQuality (P := fun _ ↦ Bool) congressTable2Features {⟨4, true⟩} congressAttackerT1 =
        13 / 20 ∧
      gainQuality (P := fun _ ↦ Bool) congressTable2Features {⟨5, true⟩} congressAttackerT1 =
        13 / 20 := by
  rw [show congressTable2Features = table2FeaturesB from funext congressTable2Features_eq]
  exact ⟨
    gainQuality_bool_of_cards 2 2 13 (by decide) (by decide) (by decide) (by simp; norm_num),
    gainQuality_bool_of_cards 3 3 13 (by decide) (by decide) (by decide) (by simp; norm_num),
    gainQuality_bool_of_cards 11 17 13 (by decide) (by decide) (by decide) (by simp; norm_num),
    gainQuality_bool_of_cards 1 1 7 (by decide) (by decide) (by decide) (by simp; norm_num),
    gainQuality_bool_of_cards 1 1 7 (by decide) (by decide) (by decide) (by simp; norm_num),
    gainQuality_bool_of_cards 1 1 7 (by decide) (by decide) (by decide) (by simp; norm_num)⟩

private def congressTable3Closeness1Milli (v : Fin 20) : ℕ := match v.val with
  | 0 => 29 | 1 => 26 | 2 => 25 | 3 => 28 | 4 => 28
  | 5 => 23 | 6 => 20 | 7 => 29 | 8 => 31 | 9 => 27
  | 10 => 23 | 11 => 32 | 12 => 30 | 13 => 36 | 14 => 24
  | 15 => 31 | 16 => 28 | 17 => 39 | 18 => 29 | _ => 25

/-- Closeness centrality values `c^{C^1}` from Table 3 (`main.tex:1442–1462`). -/
noncomputable def congressTable3Closeness1 (v : Fin 20) : ℝ :=
  (congressTable3Closeness1Milli v : ℝ) / 1000
/-- Printed `attacker?` column of Table 3 (`main.tex:1442–1462`), which has `14` attackers
rather than the `7` attackers of Tables 1–2 (`congressAttackerT1`). -/
def congressTable3Attacker (v : Fin 20) : Bool :=
  match v.val with | 0 | 3 | 4 | 12 | 15 | 18 => false | _ => true
/-- Printed `non-attacker?` column of Table 3 (`main.tex:1442–1462`). -/
def congressTable3NonAttacker (v : Fin 20) : Bool := !congressTable3Attacker v

/-- Closeness threshold features `p_1 = (c^{C^1} < 0.024)` and `p_2 = (c^{C^1} > 0.027)`
(`main.tex:1429–1433`). -/
noncomputable def congressTable3Features (j : Fin 2) : Fin 20 → Bool := match j.val with
  | 0 => ltThresholdFeature congressTable3Closeness1 (0.024 : ℝ)
  | _ => gtThresholdFeature congressTable3Closeness1 (0.027 : ℝ)

private def table3FeaturesB (j : Fin 2) (v : Fin 20) : Bool := match j.val with
  | 0 => decide (congressTable3Closeness1Milli v < 24)
  | _ => decide (27 < congressTable3Closeness1Milli v)

private lemma congressTable3Features_eq (j : Fin 2) :
    congressTable3Features j = table3FeaturesB j := by
  ext v; fin_cases j <;>
    dsimp only [congressTable3Features, table3FeaturesB, congressTable3Closeness1] <;>
    first | exact ltThresholdFeature_milli (by norm_num) v
          | exact gtThresholdFeature_milli (by norm_num) v

/-- Printed `p_1, p_2` indicator columns of Table 3 (`main.tex:1442–1462`). -/
def congressTable3PrintedCols (v : Fin 20) (j : Fin 2) : Bool :=
  match j.val with | 0 => decide (v.val ∉ [1, 2, 5, 6, 10, 14]) | _ => decide (v.val ∈ [5, 6, 10])

private lemma patternSupportCard_bool {I α : Type*} [Fintype I] (feat : α → I → Bool) (a : α) :
    patternSupportCard (P := fun _ ↦ Bool) feat {⟨a, true⟩} =
      (Finset.univ.filter fun i ↦ feat a i = true).card := by
  rw [patternSupportCard_def]; congr 1; ext i; simp

/-- Exact Table 3 supports and `gainQuality` values under Table 1's attacker partition:
`p_1 = (c^{C^1} < 0.024)` has support `3` and quality `7/20` (`main.tex:1481`), strict
`p_2 = (c^{C^1} > 0.027)` has support `12`, `5` attackers, and quality `1/15`, while non-strict
`c^{C^1} ≥ 0.027` has support `13`, `6` attackers, and quality `29/260` (`main.tex:1482`). -/
theorem congressTable3_gainQuality :
    patternSupportCard (P := fun _ ↦ Bool) congressTable3Features {⟨0, true⟩} = 3 ∧
      gainQuality (P := fun _ ↦ Bool) congressTable3Features {⟨0, true⟩} congressNonAttackerT1 =
        7 / 20 ∧
      patternSupportCard (P := fun _ ↦ Bool) congressTable3Features {⟨1, true⟩} = 12 ∧
      gainQuality (P := fun _ ↦ Bool) congressTable3Features {⟨1, true⟩} congressAttackerT1 =
        1 / 15 ∧
      gainQuality (P := fun _ ↦ Bool)
          (fun _ : Unit ↦ fun v ↦
            by classical exact decide ((0.027 : ℝ) ≤ congressTable3Closeness1 v))
          {⟨(), true⟩} congressAttackerT1 =
        29 / 260 := by
  have hge_eq : (fun v : Fin 20 ↦
      by classical exact decide ((0.027 : ℝ) ≤ congressTable3Closeness1 v)) =
      fun v ↦ decide (27 ≤ congressTable3Closeness1Milli v) := by
    ext v; rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, congressTable3Closeness1,
      show (0.027 : ℝ) = ((27 : ℕ) : ℝ) / 1000 by norm_num,
      div_le_div_iff_of_pos_right (by norm_num), Nat.cast_le]
  rw [show congressTable3Features = table3FeaturesB from funext congressTable3Features_eq, hge_eq]
  exact ⟨by rw [patternSupportCard_bool]; decide,
    gainQuality_bool_of_cards 3 3 13 (by decide) (by decide) (by decide) (by simp; norm_num),
    by rw [patternSupportCard_bool]; decide,
    gainQuality_bool_of_cards 5 12 7 (by decide) (by decide) (by decide) (by simp; norm_num),
    gainQuality_bool_of_cards 6 13 7 (by decide) (by decide) (by decide) (by simp; norm_num)⟩

/-- Comparison with Table 3's printed `attacker?` / `non-attacker?` and `p_1` / `p_2` columns:
Table 3 differs from Table 1's attacker partition (`14` vs `7` attackers), yields `-3/10` and
`-1/5` on its own partition, swaps `p_1` and `p_2`, and includes rows `9` and `19` in printed
`p_1`. -/
theorem congressTable3_table_errata : congressTable3Attacker ≠ congressAttackerT1 ∧
    gainQuality (P := fun _ ↦ Bool) congressTable3Features {⟨0, true⟩} congressTable3NonAttacker =
      -3 / 10 ∧
    gainQuality (P := fun _ ↦ Bool) congressTable3Features {⟨1, true⟩} congressTable3Attacker =
      -1 / 5 ∧
    (∀ v : Fin 20, congressTable3Features 0 v = congressTable3PrintedCols v 1) ∧
    (∀ v : Fin 20, v ≠ 9 → v ≠ 19 →
      congressTable3Features 1 v = congressTable3PrintedCols v 0) ∧
    congressTable3Features 1 9 = false ∧ congressTable3PrintedCols 9 0 = true ∧
    congressTable3Features 1 19 = false ∧ congressTable3PrintedCols 19 0 = true := by
  rw [show congressTable3Features = table3FeaturesB from funext congressTable3Features_eq]
  exact ⟨fun h ↦ by have := congrFun h 1; revert this; decide,
    gainQuality_bool_of_cards 0 3 6 (by decide) (by decide) (by decide) (by simp; norm_num),
    gainQuality_bool_of_cards 6 12 14 (by decide) (by decide) (by decide) (by simp; norm_num),
    by decide, by decide, by decide, by decide, by decide, by decide⟩

end CongressTables

section OutlookFeatures

variable {V : Type*}

/-- Maximum dimension `dim(σ) = σ.card - 1` of a `v`-containing facet of `Δ` (`main.tex:1500`). -/
noncomputable def maxVertexFacetDim [Finite V] (Δ : AbstractSimplicialComplex V) (v : V) : ℕ := by
  classical
  let _ := Fintype.ofFinite V
  exact (Finset.univ.filter fun σ : Finset V ↦ Maximal (· ∈ Δ) σ ∧ v ∈ σ).sup fun σ ↦ σ.card - 1
/-- Definitional `Finset.sup` form for `maxVertexFacetDim`. -/
theorem maxVertexFacetDim_eq_sup [Fintype V] (Δ : AbstractSimplicialComplex V) (v : V)
    [DecidablePred (fun σ : Finset V ↦ Maximal (· ∈ Δ) σ ∧ v ∈ σ)] : maxVertexFacetDim Δ v =
      (Finset.univ.filter fun σ : Finset V ↦ Maximal (· ∈ Δ) σ ∧ v ∈ σ).sup
        fun σ ↦ σ.card - 1 := by
  classical
  rw [maxVertexFacetDim]; congr 1; ext σ; simp
/-- Maximum dimension `dim(σ) = σ.card - 1` over all simplices `σ ∈ Δ` containing `v`. -/
noncomputable def maxVertexSimplexDim [Finite V] (Δ : AbstractSimplicialComplex V) (v : V) :
    ℕ := by
  classical
  let _ := Fintype.ofFinite V
  exact (Finset.univ.filter fun σ : Finset V ↦ σ ∈ Δ ∧ v ∈ σ).sup fun σ ↦ σ.card - 1
/-- Definitional `Finset.sup` form for `maxVertexSimplexDim`. -/
theorem maxVertexSimplexDim_eq_sup [Fintype V] (Δ : AbstractSimplicialComplex V) (v : V)
    [DecidablePred (fun σ : Finset V ↦ σ ∈ Δ ∧ v ∈ σ)] : maxVertexSimplexDim Δ v =
      (Finset.univ.filter fun σ : Finset V ↦ σ ∈ Δ ∧ v ∈ σ).sup fun σ ↦ σ.card - 1 := by
  classical
  rw [maxVertexSimplexDim]; congr 1; ext σ; simp

private lemma exists_facet_superset [Finite V] (Δ : AbstractSimplicialComplex V)
    {σ : Finset V} (hσ : σ ∈ Δ) : ∃ τ : Finset V, Maximal (· ∈ Δ) τ ∧ σ ⊆ τ := by
  classical
  let _ := Fintype.ofFinite V
  let S : Finset (Finset V) := Finset.univ.filter fun τ : Finset V ↦ τ ∈ Δ ∧ σ ⊆ τ
  have hS : S.Nonempty := ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ, Finset.Subset.rfl⟩⟩
  obtain ⟨τ, hτS, hmax⟩ := Finset.exists_max_image S Finset.card hS
  have hτ := (Finset.mem_filter.mp hτS).2
  refine ⟨τ, ⟨hτ.1, fun η hη hτη ↦ (Finset.eq_of_subset_of_card_le hτη (hmax η
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hη, hτ.2.trans hτη⟩))).symm.subset⟩, hτ.2⟩

/-- On a finite vertex type, the maximum dimension over `v`-containing facets equals the
maximum dimension over all `v`-containing simplices. -/
theorem maxVertexFacetDim_eq_maxVertexSimplexDim [Finite V] (Δ : AbstractSimplicialComplex V)
    (v : V) : maxVertexFacetDim Δ v = maxVertexSimplexDim Δ v := by
  classical
  let _ := Fintype.ofFinite V
  rw [maxVertexFacetDim_eq_sup, maxVertexSimplexDim_eq_sup]
  refine le_antisymm (Finset.sup_mono fun σ hσ ↦ ?_) (Finset.sup_le_iff.mpr fun σ hσ ↦ ?_)
  · rw [Finset.mem_filter] at hσ ⊢; exact ⟨Finset.mem_univ _, hσ.2.1.prop, hσ.2.2⟩
  · obtain ⟨hσΔ, hvσ⟩ := (Finset.mem_filter.mp hσ).2
    obtain ⟨τ, hτ, hστ⟩ := exists_facet_superset Δ hσΔ
    exact (Nat.sub_le_sub_right (Finset.card_le_card hστ) 1).trans (Finset.le_sup
      (f := fun η : Finset V ↦ η.card - 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ, hστ hvσ⟩))
/-- `maxVertexFacetDim Δ v ≤ simplicialDim Δ`. -/
theorem maxVertexFacetDim_le_simplicialDim [Finite V] (Δ : AbstractSimplicialComplex V)
    (v : V) : maxVertexFacetDim Δ v ≤ simplicialDim Δ := by
  classical
  let _ := Fintype.ofFinite V
  rw [maxVertexFacetDim_eq_sup, Finset.sup_le_iff]
  exact fun σ hσ ↦ card_sub_one_le_simplicialDim (Finset.mem_filter.mp hσ).2.1.prop
/-- Characterization of `k < maxVertexFacetDim Δ v`. -/
theorem lt_maxVertexFacetDim_iff [Finite V] {Δ : AbstractSimplicialComplex V} {v : V} {k : ℕ} :
    k < maxVertexFacetDim Δ v ↔ ∃ σ : Finset V, Maximal (· ∈ Δ) σ ∧ v ∈ σ ∧ k < σ.card - 1 := by
  classical
  let _ := Fintype.ofFinite V
  rw [maxVertexFacetDim_eq_sup]
  refine ⟨fun hk ↦ ?_, fun ⟨σ, hσ, hvσ, hk⟩ ↦ hk.trans_le (Finset.le_sup
    (f := fun τ : Finset V ↦ τ.card - 1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ, hvσ⟩))⟩
  by_contra hno; push Not at hno
  have hle : (Finset.univ.filter fun σ : Finset V ↦ Maximal (· ∈ Δ) σ ∧ v ∈ σ).sup
      (fun σ ↦ σ.card - 1) ≤ k := Finset.sup_le_iff.mpr fun σ hσ ↦
    hno σ (Finset.mem_filter.mp hσ).2.1 (Finset.mem_filter.mp hσ).2.2
  omega

private lemma vertexSimplices_nonempty [Fintype V] (Δ : AbstractSimplicialComplex V) (v : V)
    [DecidablePred (fun σ : Finset V ↦ σ ∈ Δ ∧ v ∈ σ)] :
    (Finset.univ.filter fun σ : Finset V ↦ σ ∈ Δ ∧ v ∈ σ).Nonempty :=
  ⟨{v}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Δ.singleton_mem v, Finset.mem_singleton_self v⟩⟩
private lemma vertexFacets_nonempty [Fintype V] (Δ : AbstractSimplicialComplex V) (v : V)
    [DecidablePred (fun σ : Finset V ↦ Maximal (· ∈ Δ) σ ∧ v ∈ σ)] :
    (Finset.univ.filter fun σ : Finset V ↦ Maximal (· ∈ Δ) σ ∧ v ∈ σ).Nonempty := by
  obtain ⟨τ, hτ, hvτ⟩ := exists_facet_superset Δ (Δ.singleton_mem v)
  exact ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ, hvτ (Finset.mem_singleton_self v)⟩⟩

/-- Maximal centrality `max_{v ∈ σ, σ ∈ Δ} c_σ` over simplices containing `v`
(`main.tex:1501`). -/
noncomputable def maxVertexSimplexCentrality [Finite V] (Δ : AbstractSimplicialComplex V)
    (c : Finset V → ℝ) (v : V) : ℝ := by
  classical
  let _ := Fintype.ofFinite V
  exact (Finset.univ.filter fun σ : Finset V ↦ σ ∈ Δ ∧ v ∈ σ).sup'
    (vertexSimplices_nonempty Δ v) c
/-- Definitional `Finset.sup'` form for `maxVertexSimplexCentrality`. -/
theorem maxVertexSimplexCentrality_eq_sup' [Fintype V] (Δ : AbstractSimplicialComplex V)
    (c : Finset V → ℝ) (v : V) [DecidablePred (fun σ : Finset V ↦ σ ∈ Δ ∧ v ∈ σ)]
    (hne : (Finset.univ.filter fun σ : Finset V ↦ σ ∈ Δ ∧ v ∈ σ).Nonempty) :
    maxVertexSimplexCentrality Δ c v =
      (Finset.univ.filter fun σ : Finset V ↦ σ ∈ Δ ∧ v ∈ σ).sup' hne c := by
  classical
  rw [maxVertexSimplexCentrality]; refine le_antisymm ?_ ?_ <;>
    refine Finset.sup'_le _ _ fun σ hσ ↦ Finset.le_sup' c ?_ <;> simpa using hσ
/-- Maximal centrality over `v`-containing facets of `Δ` (`main.tex:1501` prose). -/
noncomputable def maxVertexFacetCentrality [Finite V] (Δ : AbstractSimplicialComplex V)
    (c : Finset V → ℝ) (v : V) : ℝ := by
  classical
  let _ := Fintype.ofFinite V
  exact (Finset.univ.filter fun σ : Finset V ↦ Maximal (· ∈ Δ) σ ∧ v ∈ σ).sup'
    (vertexFacets_nonempty Δ v) c
/-- Definitional `Finset.sup'` form for `maxVertexFacetCentrality`. -/
theorem maxVertexFacetCentrality_eq_sup' [Fintype V] (Δ : AbstractSimplicialComplex V)
    (c : Finset V → ℝ) (v : V) [DecidablePred (fun σ : Finset V ↦ Maximal (· ∈ Δ) σ ∧ v ∈ σ)]
    (hne : (Finset.univ.filter fun σ : Finset V ↦ Maximal (· ∈ Δ) σ ∧ v ∈ σ).Nonempty) :
    maxVertexFacetCentrality Δ c v =
      (Finset.univ.filter fun σ : Finset V ↦ Maximal (· ∈ Δ) σ ∧ v ∈ σ).sup' hne c := by
  classical
  rw [maxVertexFacetCentrality]; refine le_antisymm ?_ ?_ <;>
    refine Finset.sup'_le _ _ fun σ hσ ↦ Finset.le_sup' c ?_ <;> simpa using hσ
/-- `maxVertexFacetCentrality Δ c v ≤ maxVertexSimplexCentrality Δ c v`. -/
theorem maxVertexFacetCentrality_le_maxVertexSimplexCentrality [Finite V]
    (Δ : AbstractSimplicialComplex V) (c : Finset V → ℝ) (v : V) :
    maxVertexFacetCentrality Δ c v ≤ maxVertexSimplexCentrality Δ c v := by
  classical
  let _ := Fintype.ofFinite V
  rw [maxVertexFacetCentrality_eq_sup' Δ c v (vertexFacets_nonempty Δ v),
    maxVertexSimplexCentrality_eq_sup' Δ c v (vertexSimplices_nonempty Δ v)]
  exact Finset.sup'_le _ _ fun σ hσ ↦ Finset.le_sup' c (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2.1.prop, (Finset.mem_filter.mp hσ).2.2⟩)
/-- For inclusion-monotone `c`, `maxVertexFacetCentrality` equals `maxVertexSimplexCentrality`. -/
theorem maxVertexFacetCentrality_eq_of_mono [Finite V] (Δ : AbstractSimplicialComplex V)
    (c : Finset V → ℝ) (v : V) (hmono : ∀ σ τ, σ ∈ Δ → τ ∈ Δ → σ ⊆ τ → c σ ≤ c τ) :
    maxVertexFacetCentrality Δ c v = maxVertexSimplexCentrality Δ c v := by
  classical
  let _ := Fintype.ofFinite V
  refine le_antisymm (maxVertexFacetCentrality_le_maxVertexSimplexCentrality Δ c v) ?_
  rw [maxVertexFacetCentrality_eq_sup' Δ c v (vertexFacets_nonempty Δ v),
    maxVertexSimplexCentrality_eq_sup' Δ c v (vertexSimplices_nonempty Δ v)]
  refine Finset.sup'_le _ _ fun σ hσ ↦ ?_
  obtain ⟨hσΔ, hvσ⟩ := (Finset.mem_filter.mp hσ).2
  obtain ⟨τ, hτ, hστ⟩ := exists_facet_superset Δ hσΔ
  exact (hmono σ τ hσΔ hτ.prop hστ).trans (Finset.le_sup' c
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ, hστ hvσ⟩))
/-- Characterization of `k < maxVertexSimplexCentrality Δ c v`. -/
theorem lt_maxVertexSimplexCentrality_iff [Finite V] {Δ : AbstractSimplicialComplex V}
    {c : Finset V → ℝ} {v : V} {k : ℝ} :
    k < maxVertexSimplexCentrality Δ c v ↔ ∃ σ ∈ Δ, v ∈ σ ∧ k < c σ := by
  classical
  let _ := Fintype.ofFinite V
  rw [maxVertexSimplexCentrality_eq_sup' Δ c v (vertexSimplices_nonempty Δ v), Finset.lt_sup'_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]

/-- Section 6 Outlook feature `1(max_{v ∈ σ, σ ∈ Δ} dim(σ) > k)` (`main.tex:1500`). -/
noncomputable def outlookFacetDimFeature [Finite V] (Δ : AbstractSimplicialComplex V) (k : ℝ) :
    V → Bool := gtThresholdFeature (fun v ↦ (maxVertexFacetDim Δ v : ℝ)) k
/-- Definitional equation for `outlookFacetDimFeature`. -/
theorem outlookFacetDimFeature_def [Finite V] (Δ : AbstractSimplicialComplex V) (k : ℝ) :
    outlookFacetDimFeature Δ k = gtThresholdFeature (fun v ↦ (maxVertexFacetDim Δ v : ℝ)) k := by
  rfl
/-- Characterization of `outlookFacetDimFeature`. -/
@[simp, grind =] theorem outlookFacetDimFeature_eq_true_iff [Finite V]
    {Δ : AbstractSimplicialComplex V} {k : ℝ} {v : V} :
    outlookFacetDimFeature Δ k v = true ↔ k < (maxVertexFacetDim Δ v : ℝ) := by
  rw [outlookFacetDimFeature_def, gtThresholdFeature_eq_true_iff]
/-- Section 6 Outlook feature `1(max_{v ∈ σ, σ ∈ Δ} c_σ > k)` (`main.tex:1501`). -/
noncomputable def outlookSimplexCentralityFeature [Finite V] (Δ : AbstractSimplicialComplex V)
    (c : Finset V → ℝ) (k : ℝ) : V → Bool := gtThresholdFeature (maxVertexSimplexCentrality Δ c) k
/-- Definitional equation for `outlookSimplexCentralityFeature`. -/
theorem outlookSimplexCentralityFeature_def [Finite V] (Δ : AbstractSimplicialComplex V)
    (c : Finset V → ℝ) (k : ℝ) : outlookSimplexCentralityFeature Δ c k =
      gtThresholdFeature (maxVertexSimplexCentrality Δ c) k := by rfl
/-- Characterization of `outlookSimplexCentralityFeature`. -/
@[simp, grind =] theorem outlookSimplexCentralityFeature_eq_true_iff [Finite V]
    {Δ : AbstractSimplicialComplex V} {c : Finset V → ℝ} {k : ℝ} {v : V} :
    outlookSimplexCentralityFeature Δ c k v = true ↔ k < maxVertexSimplexCentrality Δ c v := by
  rw [outlookSimplexCentralityFeature_def, gtThresholdFeature_eq_true_iff]
/-- Section 6 Outlook feature `1(c_v^{C^*} > k)` (`main.tex:1503` formula). -/
noncomputable def outlookMaxClosenessFeature [Finite V] (Δ : AbstractSimplicialComplex V)
    (k : ℝ) : V → Bool := gtThresholdFeature (maxClosenessCentrality Δ) k
/-- Definitional equation for `outlookMaxClosenessFeature`. -/
theorem outlookMaxClosenessFeature_def [Finite V] (Δ : AbstractSimplicialComplex V) (k : ℝ) :
    outlookMaxClosenessFeature Δ k = gtThresholdFeature (maxClosenessCentrality Δ) k := by rfl
/-- Characterization of `outlookMaxClosenessFeature`. -/
@[simp, grind =] theorem outlookMaxClosenessFeature_eq_true_iff [Finite V]
    {Δ : AbstractSimplicialComplex V} {k : ℝ} {v : V} :
    outlookMaxClosenessFeature Δ k v = true ↔ k < maxClosenessCentrality Δ v := by
  rw [outlookMaxClosenessFeature_def, gtThresholdFeature_eq_true_iff]
/-- Section 6 Outlook feature `1(c_v^{E^*} > k)` (`main.tex:1502` prose). -/
noncomputable def outlookMaxEigenvectorFeature [Fintype V] (Δ : AbstractSimplicialComplex V)
    (k : ℝ) : V → Bool := gtThresholdFeature (maxEigenvectorCentrality Δ) k
/-- Definitional equation for `outlookMaxEigenvectorFeature`. -/
theorem outlookMaxEigenvectorFeature_def [Fintype V] (Δ : AbstractSimplicialComplex V) (k : ℝ) :
    outlookMaxEigenvectorFeature Δ k = gtThresholdFeature (maxEigenvectorCentrality Δ) k := by rfl
/-- Characterization of `outlookMaxEigenvectorFeature`. -/
@[simp, grind =] theorem outlookMaxEigenvectorFeature_eq_true_iff [Fintype V]
    {Δ : AbstractSimplicialComplex V} {k : ℝ} {v : V} :
    outlookMaxEigenvectorFeature Δ k v = true ↔ k < maxEigenvectorCentrality Δ v := by
  rw [outlookMaxEigenvectorFeature_def, gtThresholdFeature_eq_true_iff]

/-- Non-vacuity witness for Section 6 Outlook features on `exampleComplex`. -/
theorem outlook_exampleComplex_witness : maxVertexFacetDim exampleComplex (0 : Fin 5) = 2 ∧
    outlookFacetDimFeature exampleComplex 1 (0 : Fin 5) = true ∧
    outlookSimplexCentralityFeature exampleComplex (fun σ ↦ (σ.card : ℝ)) 2 (0 : Fin 5) =
      true := by
  have hmem : ({0, 1, 2} : Finset (Fin 5)) ∈ exampleComplex :=
    mem_exampleComplex_iff.mpr ⟨by decide, Or.inl Finset.Subset.rfl⟩
  have h0 : maxVertexFacetDim exampleComplex (0 : Fin 5) = 2 := by
    refine le_antisymm ((maxVertexFacetDim_le_simplicialDim exampleComplex 0).trans_eq
        simplicialDim_exampleComplex) ?_
    classical
    rw [maxVertexFacetDim_eq_maxVertexSimplexDim, maxVertexSimplexDim_eq_sup]
    have hfilt : ({0, 1, 2} : Finset (Fin 5)) ∈
        Finset.univ.filter (fun σ : Finset (Fin 5) ↦ σ ∈ exampleComplex ∧ (0 : Fin 5) ∈ σ) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem, by decide⟩
    exact Finset.le_sup (f := fun σ : Finset (Fin 5) ↦ σ.card - 1) hfilt
  refine ⟨h0, outlookFacetDimFeature_eq_true_iff.mpr (by rw [h0]; norm_num),
    outlookSimplexCentralityFeature_eq_true_iff.mpr (lt_maxVertexSimplexCentrality_iff.mpr
      ⟨{0, 1, 2}, hmem, by decide, by norm_num⟩)⟩

end OutlookFeatures

end Papers.arxiv_2408_09788
