module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Tetenov, Dmitry Drozdov, "On the
   intersection of fractal cubes", arXiv:2410.03388, https://arxiv.org/abs/2410.03388. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03388.IntersectionGraph
public import PaperLib.Dynamics.IteratedFunctionSystem.SelfSimilarDimension
public import PaperLib.MeasureTheory.Geometric.CenteredHausdorff.SelfSimilarDensity

/-!
# Dimension and Hausdorff Measure Positivity for $F_{\bm{\alpha}}$ (Section 3.3, Part 1)

This module formalizes the dimension and measure-positivity foundations of Subsection 3.3 (along
with Remark `qbma` and the dimension invariance statement at `230823.tex:485`) of Tetenov and
Drozdov (`arXiv:2410.03388`):
1. Open Set Condition, Hausdorff dimension $\dim_H K_D = \log_n \#D$, and $0 < \mu_H^s(K_D) <
   \infty$ for fractal $k$-cubes $K_D$ (including Remark `qbma` for $Q_{\bm{\alpha}}$).
2. Dimension invariance and Hausdorff measure scaling for `digitSim`, `digitWordMap`, `digitOp`,
   and graph-directed operators `structOp` (`230823.tex:485`).
3. Maximal reachable digit cardinality $\nu(\bm{\alpha})$ (`nuDeg`) and similarity exponent
   $s(\bm{\alpha}) = \log_n \nu(\bm{\alpha})$ (`dimExp`, Definition `nubma`).
4. The decomposition $F_{\bm{\alpha}} = Q_{\bm{\alpha}} \cup \bigcup_{m=0}^\infty
   T_{\bm{\alpha}\bm{\alpha}}^m(B)$ (equation `FviaB`) and the first part of Theorem `dimthm`:
   $\dim_H F_{\bm{\alpha}} = s(\bm{\alpha})$ and $0 < \mu_H^{s(\bm{\alpha})}(F_{\bm{\alpha}})$
   for every nonempty intersection $F_{\bm{\alpha}}$.
-/

open Set Metric MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_03388

public section

/-! ### Dimension and Hausdorff Measure of Fractal $k$-Cubes (Remark `qbma`) -/

private lemma isBounded_unitCube (k : ℕ) : Bornology.IsBounded (unitCube k) := by
  refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨Real.sqrt k, fun y hy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin k, ‖y i‖ ^ 2 ≤ ∑ _i : Fin k, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hyi := mem_unitCube_iff.mp hy i
        rw [Real.norm_of_nonneg hyi.1]
        nlinarith [hyi.1, hyi.2]
    _ = k := by simp

/-- Every nonempty digit set $D \subseteq \{0, \dots, n-1\}^k$ ($n \ge 2$) satisfies the Open Set
Condition on `EuclideanSpace ℝ (Fin k)`, witnessed by the open unit cube `interior (unitCube k)`.
-/
theorem satisfiesOSC_fractalCube {k n : ℕ} (hn : 2 ≤ n) {D : Finset (Fin k → ℤ)}
    (hD : IsDigitSet n D) (hne : D.Nonempty) :
    let _ : Nonempty D := ⟨⟨hne.choose, hne.choose_spec⟩⟩
    Dynamics.SatisfiesOSC (fun d : D ↦ digitSim n d.1) := by
  let _ : Nonempty D := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  let U : Set (EuclideanSpace ℝ (Fin k)) := interior (unitCube k)
  have hU_open : IsOpen U := isOpen_interior
  have hU_bdd : Bornology.IsBounded U := (isBounded_unitCube k).subset interior_subset
  have hU_ne : U.Nonempty := by
    refine ⟨cubeCenter k, ?_⟩
    dsimp only [U]
    rw [interior_unitCube]
    intro i
    simp [cubeCenter_apply]
    norm_num
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine ⟨U, hU_open, hU_bdd, hU_ne, fun d _ hx ↦ ?_, fun d₁ d₂ hne_d ↦ ?_⟩
  · rcases hx with ⟨y, hyU, rfl⟩
    dsimp only [U] at hyU ⊢
    rw [interior_unitCube] at hyU ⊢
    intro i
    have hyi := hyU i
    have hdi := isDigitSet_iff.mp hD d.1 d.2 i
    have hdi0 : (0 : ℝ) ≤ (d.1 i : ℝ) := by exact_mod_cast hdi.1
    have hdi1 : (d.1 i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hdi.2
    simp only [digitSim_apply, PiLp.smul_apply, PiLp.add_apply, toEuc_apply,
      smul_eq_mul, mem_Ioo] at hyi ⊢
    exact ⟨mul_pos (inv_pos.mpr hn_pos) (by linarith [hyi.1]),
      (inv_mul_lt_iff₀ hn_pos).mpr (by linarith [hyi.2])⟩
  · dsimp only
    rw [Set.disjoint_left]
    rintro _ ⟨x, hxU, rfl⟩ ⟨y, hyU, hxy⟩
    dsimp only [U] at hxU hyU
    rw [interior_unitCube] at hxU hyU
    have hcoord_ne : ∃ i : Fin k, d₁.1 i ≠ d₂.1 i := by
      by_contra hnone
      apply hne_d
      ext i
      push Not at hnone
      exact hnone i
    obtain ⟨i, hi⟩ := hcoord_ne
    have hxi := hxU i
    have hyi := hyU i
    have hcoord := congr_arg (fun z : EuclideanSpace ℝ (Fin k) ↦ z i) hxy
    simp only [digitSim_apply, PiLp.smul_apply, PiLp.add_apply, toEuc_apply, smul_eq_mul] at hcoord
    have hmul := congr_arg ((n : ℝ) * ·) hcoord
    rw [mul_inv_cancel_left₀ hn_pos.ne', mul_inv_cancel_left₀ hn_pos.ne'] at hmul
    simp only [mem_Ioo] at hxi hyi
    have hgt : (-1 : ℝ) < (d₁.1 i : ℝ) - (d₂.1 i : ℝ) := by linarith
    have hlt : (d₁.1 i : ℝ) - (d₂.1 i : ℝ) < 1 := by linarith
    have hgt_int : (-1 : ℤ) < d₁.1 i - d₂.1 i := by exact_mod_cast hgt
    have hlt_int : d₁.1 i - d₂.1 i < 1 := by exact_mod_cast hlt
    omega

private lemma attractor_eq_fractalCube {k n : ℕ} (hn : 2 ≤ n) {D : Finset (Fin k → ℤ)}
    (hne : D.Nonempty) :
    let _ : Nonempty D := ⟨⟨hne.choose, hne.choose_spec⟩⟩
    ((Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity
        (fun d : D ↦ isContractingSimilarity_digitSim hn d.1)).attractor :
      Set (EuclideanSpace ℝ (Fin k))) = fractalCube n D := by
  let _ : Nonempty D := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  let hhyp := Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity
    (fun d : D ↦ isContractingSimilarity_digitSim hn d.1)
  refine eq_fractalCube_of_isCompact_fixed hn hhyp.attractor.isCompact
    (fun _ ↦ hhyp.attractor.nonempty) ?_
  have hfix := Dynamics.iUnion_image_attractor hhyp.isHyperbolicIFS
  rw [← hhyp.attractor_eq] at hfix
  conv_lhs => rw [← hfix]
  ext x
  simp

/-- The Hausdorff dimension of a nonempty fractal $k$-cube $K_D$ of order $n \ge 2$ equals
$\log_n(\#D) = \log(\#D) / \log n$. -/
theorem fractalCube_dimH {k n : ℕ} (hn : 2 ≤ n) {D : Finset (Fin k → ℤ)}
    (hD : IsDigitSet n D) (hne : D.Nonempty) :
    dimH (fractalCube n D) = ENNReal.ofReal (Real.log (D.card : ℝ) / Real.log (n : ℝ)) := by
  let _ : Nonempty D := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  have hdim := Dynamics.dimH_attractor_eq_similarityDim_of_satisfiesOSC
    (fun d : D ↦ isContractingSimilarity_digitSim hn d.1) (satisfiesOSC_fractalCube hn hD hne)
  rw [attractor_eq_fractalCube hn hne] at hdim
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hsim := Dynamics.similarityDim_const (ι := D) (ρ := (n : ℝ)⁻¹)
    (inv_pos.mpr hn_pos) (inv_lt_one_of_one_lt₀ hn_gt)
  rw [hsim, Fintype.card_coe, Real.log_inv, neg_neg] at hdim
  exact hdim

/-- Dimension upper bound $\dim_H K_D \le \log_n(\#D)$ valid even when $D = \emptyset$. -/
theorem fractalCube_dimH_le {k n : ℕ} (hn : 2 ≤ n) {D : Finset (Fin k → ℤ)}
    (hD : IsDigitSet n D) :
    dimH (fractalCube n D) ≤ ENNReal.ofReal (Real.log (D.card : ℝ) / Real.log (n : ℝ)) := by
  by_cases hne : D.Nonempty
  · exact (fractalCube_dimH hn hD hne).le
  · have hDe : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst hDe
    simp [fractalCube_empty]

private lemma k_ne_zero_of_two_le_card {k : ℕ} {D : Finset (Fin k → ℤ)} (hcard : 2 ≤ D.card) :
    k ≠ 0 := by
  intro hk0
  subst hk0
  have hle : D.card ≤ 1 := Finset.card_le_one.mpr fun a _ b _ ↦ Subsingleton.elim a b
  omega

/-- For any nonempty digit set $D$ of order $n \ge 2$, the fractal $k$-cube $K_D$ has strictly
positive and finite Hausdorff measure in dimension $s = \log_n(\#D)$. -/
theorem fractalCube_hausdorffMeasure_pos_and_lt_top {k n : ℕ} (hn : 2 ≤ n)
    {D : Finset (Fin k → ℤ)} (hD : IsDigitSet n D) (hne : D.Nonempty) :
    let s : ℝ := Real.log (D.card : ℝ) / Real.log (n : ℝ)
    0 < μH[s] (fractalCube n D) ∧ μH[s] (fractalCube n D) < ⊤ := by
  dsimp only
  rcases Nat.lt_or_ge D.card 2 with hlt | hge
  · have hcard1 : D.card = 1 := by
      have hpos := Finset.card_pos.mpr hne
      omega
    obtain ⟨d, rfl⟩ := Finset.card_eq_one.mp hcard1
    have hs0 : Real.log (({d} : Finset (Fin k → ℤ)).card : ℝ) / Real.log (n : ℝ) = 0 := by
      simp
    have hK_single : fractalCube n ({d} : Finset (Fin k → ℤ)) =
        {((n : ℝ) - 1)⁻¹ • toEuc d} := by
      refine (eq_fractalCube_of_isCompact_fixed hn isCompact_singleton
        (fun _ ↦ ⟨_, rfl⟩) ?_).symm
      simp only [Finset.mem_singleton, iUnion_iUnion_eq_left, image_singleton]
      exact congrArg singleton (digitSim_fixedPoint hn d).symm
    rw [hs0, hK_single, MeasureTheory.Measure.hausdorffMeasure_zero_singleton]
    exact ⟨zero_lt_one, ENNReal.one_lt_top⟩
  · have hk0 : k ≠ 0 := k_ne_zero_of_two_le_card hge
    let _ : NeZero k := ⟨hk0⟩
    let _ : Nonempty D := ⟨⟨hne.choose, hne.choose_spec⟩⟩
    have hcardD : 2 ≤ Fintype.card D := by simpa [Fintype.card_coe] using hge
    have hm := PaperLib.MeasureTheory.hausdorffMeasure_attractor_pos_and_lt_top hcardD
      (fun d : D ↦ isContractingSimilarity_digitSim hn d.1)
      (satisfiesOSC_fractalCube hn hD hne)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hsim := Dynamics.similarityDim_const (ι := D) (ρ := (n : ℝ)⁻¹)
      (inv_pos.mpr hn_pos) (inv_lt_one_of_one_lt₀ hn_gt)
    rw [hsim, Fintype.card_coe, Real.log_inv, neg_neg] at hm
    rwa [attractor_eq_fractalCube hn hne] at hm

/-- Remark 8 (`qbma`), dimension part: if $G_{\bm{\alpha}} \ne \emptyset$, then
$\dim_H Q_{\bm{\alpha}} = \log_n(\#G_{\bm{\alpha}})$, and in general $\mu_H^s(Q_{\bm{\alpha}})$
is positive and finite for $s = \log_n(\#G_{\bm{\alpha}})$. -/
theorem fractalCube_interDigit_dimH {k n : ℕ} (hn : 2 ≤ n)
    {D₁ D₂ : Finset (Fin k → ℤ)} (hD₁ : IsDigitSet n D₁) (α : FaceCode k)
    (hne : (interDigit n D₁ D₂ α).Nonempty) :
    dimH (fractalCube n (interDigit n D₁ D₂ α)) =
      ENNReal.ofReal (Real.log ((interDigit n D₁ D₂ α).card : ℝ) / Real.log (n : ℝ)) :=
  fractalCube_dimH hn (isDigitSet_interDigit hD₁ α) hne

theorem fractalCube_interDigit_hausdorffMeasure_pos_and_lt_top {k n : ℕ} (hn : 2 ≤ n)
    {D₁ D₂ : Finset (Fin k → ℤ)} (hD₁ : IsDigitSet n D₁) (α : FaceCode k)
    (hne : (interDigit n D₁ D₂ α).Nonempty) :
    let s : ℝ := Real.log ((interDigit n D₁ D₂ α).card : ℝ) / Real.log (n : ℝ)
    0 < μH[s] (fractalCube n (interDigit n D₁ D₂ α)) ∧
      μH[s] (fractalCube n (interDigit n D₁ D₂ α)) < ⊤ :=
  fractalCube_hausdorffMeasure_pos_and_lt_top hn (isDigitSet_interDigit hD₁ α) hne

/-! ### Dimension Invariance and Scaling Under `digitSim`, `digitWordMap`, and `structOp` -/

lemma bijective_digitWordMap {k n : ℕ} (hn : 2 ≤ n) (w : List (Fin k → ℤ)) :
    Function.Bijective (digitWordMap n w) := by
  induction w with
  | nil => simpa using Function.bijective_id
  | cons d u ih =>
    rw [digitWordMap_cons]
    exact (bijective_digitSim hn d).comp ih

lemma dist_digitWordMap_eq {k n : ℕ} (hn : 2 ≤ n) (w : List (Fin k → ℤ))
    (x y : EuclideanSpace ℝ (Fin k)) :
    dist (digitWordMap n w x) (digitWordMap n w y) = ((n : ℝ)⁻¹) ^ w.length * dist x y := by
  induction w with
  | nil => simp
  | cons d u ih =>
    simp only [digitWordMap_cons, Function.comp_apply, List.length_cons, pow_succ']
    rw [(isContractingSimilarity_digitSim hn d).dist_eq, ih, mul_assoc]

theorem dimH_digitSim_image {k n : ℕ} (hn : 2 ≤ n) (d : Fin k → ℤ)
    (A : Set (EuclideanSpace ℝ (Fin k))) :
    dimH (digitSim n d '' A) = dimH A := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlip : LipschitzWith (Real.toNNReal (n : ℝ)⁻¹) (digitSim n d) :=
    (isContractingSimilarity_digitSim hn d).lipschitzWith
  have hanti : AntilipschitzWith (Real.toNNReal (n : ℝ)) (digitSim n d) := by
    refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
    rw [Real.coe_toNNReal (n : ℝ) hn_pos.le,
      (isContractingSimilarity_digitSim hn d).dist_eq x y, mul_inv_cancel_left₀ hn_pos.ne']
  exact le_antisymm (hlip.dimH_image_le A) (hanti.le_dimH_image A)

theorem dimH_digitWordMap_image {k n : ℕ} (hn : 2 ≤ n) (w : List (Fin k → ℤ))
    (A : Set (EuclideanSpace ℝ (Fin k))) :
    dimH (digitWordMap n w '' A) = dimH A := by
  induction w with
  | nil => simp
  | cons d u ih =>
    rw [digitWordMap_cons, image_comp, dimH_digitSim_image hn d, ih]

theorem hausdorffMeasure_digitSim_image {k n : ℕ} (hn : 2 ≤ n) (d : Fin k → ℤ)
    {s : ℝ} (hs : 0 ≤ s) (A : Set (EuclideanSpace ℝ (Fin k))) :
    μH[s] (digitSim n d '' A) = ENNReal.ofReal ((n : ℝ)⁻¹) ^ s * μH[s] A := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  exact PaperLib.MeasureTheory.hausdorffMeasure_image_similarity_bijective
    (bijective_digitSim hn d)
    (inv_pos.mpr hn_pos) (fun x y ↦ (isContractingSimilarity_digitSim hn d).dist_eq x y) hs A

theorem hausdorffMeasure_digitWordMap_image {k n : ℕ} (hn : 2 ≤ n) (w : List (Fin k → ℤ))
    {s : ℝ} (hs : 0 ≤ s) (A : Set (EuclideanSpace ℝ (Fin k))) :
    μH[s] (digitWordMap n w '' A) =
      ENNReal.ofReal (((n : ℝ)⁻¹) ^ w.length) ^ s * μH[s] A := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  exact PaperLib.MeasureTheory.hausdorffMeasure_image_similarity_bijective
    (bijective_digitWordMap hn w)
    (pow_pos (inv_pos.mpr hn_pos) w.length) (dist_digitWordMap_eq hn w) hs A

theorem dimH_digitOp_le {k n : ℕ} (hn : 2 ≤ n) (D : Finset (Fin k → ℤ))
    (A : Set (EuclideanSpace ℝ (Fin k))) :
    dimH (digitOp n D A) ≤ dimH A := by
  rw [digitOp_apply]
  rw [dimH_iUnion]
  refine iSup_le fun d ↦ ?_
  rw [dimH_iUnion]
  refine iSup_le fun _ ↦ ?_
  exact (dimH_digitSim_image hn d A).le

theorem dimH_digitOp_eq {k n : ℕ} (hn : 2 ≤ n) {D : Finset (Fin k → ℤ)} (hD : D.Nonempty)
    (A : Set (EuclideanSpace ℝ (Fin k))) :
    dimH (digitOp n D A) = dimH A := by
  refine le_antisymm (dimH_digitOp_le hn D A) ?_
  obtain ⟨d, hd⟩ := hD
  rw [← dimH_digitSim_image hn d A, digitOp_apply]
  exact dimH_mono fun z hz ↦ mem_iUnion₂.mpr ⟨d, hd, hz⟩

/-- Dimension invariance (`230823.tex:485`): every non-empty graph-directed operator
$T_{\bm{\alpha}\bm{\beta}}$ preserves Hausdorff dimension. -/
theorem dimH_structOp_eq {k n : ℕ} (hn : 2 ≤ n) {D₁ D₂ : Finset (Fin k → ℤ)}
    {α β : FaceCode k} (hG : (edgeDigit n D₁ D₂ α β).Nonempty)
    (X : Set (EuclideanSpace ℝ (Fin k))) :
    dimH (structOp n D₁ D₂ α β X) = dimH X := by
  rw [structOp_apply, ← digitOp_apply]
  exact dimH_digitOp_eq hn hG X

theorem dimH_structOp_le {k n : ℕ} (hn : 2 ≤ n) (D₁ D₂ : Finset (Fin k → ℤ))
    (α β : FaceCode k) (X : Set (EuclideanSpace ℝ (Fin k))) :
    dimH (structOp n D₁ D₂ α β X) ≤ dimH X := by
  rw [structOp_apply, ← digitOp_apply]
  exact dimH_digitOp_le hn _ X

theorem hausdorffMeasure_digitOp_le {k n : ℕ} (hn : 2 ≤ n) (D : Finset (Fin k → ℤ))
    {s : ℝ} (hs : 0 ≤ s) (A : Set (EuclideanSpace ℝ (Fin k))) :
    μH[s] (digitOp n D A) ≤ (D.card : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ)⁻¹) ^ s * μH[s] A := by
  rw [digitOp_apply]
  calc μH[s] (⋃ d ∈ D, digitSim n d '' A)
      ≤ ∑ d ∈ D, μH[s] (digitSim n d '' A) := measure_biUnion_finset_le D _
    _ = ∑ _d ∈ D, ENNReal.ofReal ((n : ℝ)⁻¹) ^ s * μH[s] A := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        exact hausdorffMeasure_digitSim_image hn d hs A
    _ = (D.card : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ)⁻¹) ^ s * μH[s] A := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

theorem hausdorffMeasure_digitOp_iterate_le {k n : ℕ} (hn : 2 ≤ n) (D : Finset (Fin k → ℤ))
    {s : ℝ} (hs : 0 ≤ s) (A : Set (EuclideanSpace ℝ (Fin k))) (m : ℕ) :
    μH[s] ((digitOp n D)^[m] A) ≤
      ((D.card : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ)⁻¹) ^ s) ^ m * μH[s] A := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    calc μH[s] (digitOp n D ((digitOp n D)^[m] A))
        ≤ (D.card : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ)⁻¹) ^ s *
            μH[s] ((digitOp n D)^[m] A) := hausdorffMeasure_digitOp_le hn D hs _
      _ ≤ (D.card : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ)⁻¹) ^ s *
            (((D.card : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ)⁻¹) ^ s) ^ m * μH[s] A) :=
          mul_le_mul_right ih _
      _ = ((D.card : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ)⁻¹) ^ s) ^ (m + 1) * μH[s] A := by
          simp only [pow_succ', mul_assoc]

/-! ### Maximal Reachable Digit Cardinality $\nu(\bm{\alpha})$ and Exponent $s(\bm{\alpha})$ -/

/-- Definition 4 (`nubma`): $\nu(\bm{\alpha}) = \max \{\#G_{\bm{\beta}} : \bm{\beta} \succcurlyeq
\bm{\alpha}\}$. -/
noncomputable def nuDeg {k : ℕ} (n : ℕ) (D₁ D₂ : Finset (Fin k → ℤ))
    (α : FaceCode k) : ℕ :=
  by
    classical
    exact (Finset.univ.filter fun β : FaceCode k ↦ structReachEq n D₁ D₂ α β).sup
      fun β ↦ (interDigit n D₁ D₂ β).card

lemma nuDeg_def {k : ℕ} (n : ℕ) (D₁ D₂ : Finset (Fin k → ℤ)) (α : FaceCode k) :
    nuDeg n D₁ D₂ α =
      by
        classical
        exact (Finset.univ.filter fun β : FaceCode k ↦ structReachEq n D₁ D₂ α β).sup
          fun β ↦ (interDigit n D₁ D₂ β).card := by
  unfold nuDeg; rfl

/-- Definition 4 (`nubma`): $s(\bm{\alpha}) = \log_n \nu(\bm{\alpha})$. -/
noncomputable def dimExp {k : ℕ} (n : ℕ) (D₁ D₂ : Finset (Fin k → ℤ))
    (α : FaceCode k) : ℝ :=
  Real.log (nuDeg n D₁ D₂ α : ℝ) / Real.log (n : ℝ)

lemma dimExp_def {k : ℕ} (n : ℕ) (D₁ D₂ : Finset (Fin k → ℤ)) (α : FaceCode k) :
    dimExp n D₁ D₂ α = Real.log (nuDeg n D₁ D₂ α : ℝ) / Real.log (n : ℝ) := by
  unfold dimExp; rfl

lemma card_interDigit_le_nuDeg {k n : ℕ} {D₁ D₂ : Finset (Fin k → ℤ)} {α β : FaceCode k}
    (h : structReachEq n D₁ D₂ α β) :
    (interDigit n D₁ D₂ β).card ≤ nuDeg n D₁ D₂ α := by
  classical
  rw [nuDeg_def]
  exact Finset.le_sup (f := fun γ ↦ (interDigit n D₁ D₂ γ).card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ β, h⟩)

lemma nuDeg_le_of_reachEq {k n : ℕ} {D₁ D₂ : Finset (Fin k → ℤ)} {α β : FaceCode k}
    (h : structReachEq n D₁ D₂ α β) :
    nuDeg n D₁ D₂ β ≤ nuDeg n D₁ D₂ α := by
  classical
  rw [nuDeg_def]
  refine Finset.sup_le fun γ hγ ↦ ?_
  exact card_interDigit_le_nuDeg (structReachEq_trans h (Finset.mem_filter.mp hγ).2)

lemma nuDeg_le_of_reach {k n : ℕ} {D₁ D₂ : Finset (Fin k → ℤ)} {α β : FaceCode k}
    (h : structReach n D₁ D₂ α β) :
    nuDeg n D₁ D₂ β ≤ nuDeg n D₁ D₂ α :=
  nuDeg_le_of_reachEq (structReachEq_of_reach h)

lemma exists_reachEq_card_eq_nuDeg {k : ℕ} (n : ℕ) (D₁ D₂ : Finset (Fin k → ℤ)) (α : FaceCode k) :
    ∃ β : FaceCode k, structReachEq n D₁ D₂ α β ∧
      (interDigit n D₁ D₂ β).card = nuDeg n D₁ D₂ α := by
  classical
  let S := Finset.univ.filter fun β : FaceCode k ↦ structReachEq n D₁ D₂ α β
  have hS : S.Nonempty :=
    ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ α, structReachEq_refl (n := n) D₁ D₂ α⟩⟩
  obtain ⟨β, hβS, hβ_max⟩ := S.exists_mem_eq_sup hS (fun β ↦ (interDigit n D₁ D₂ β).card)
  exact ⟨β, (Finset.mem_filter.mp hβS).2, by rw [nuDeg_def, hβ_max]⟩

lemma dimExp_le_of_reachEq {k n : ℕ} (hn : 2 ≤ n) {D₁ D₂ : Finset (Fin k → ℤ)}
    {α β : FaceCode k} (h : structReachEq n D₁ D₂ α β) :
    dimExp n D₁ D₂ β ≤ dimExp n D₁ D₂ α := by
  have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt
  have hnu : nuDeg n D₁ D₂ β ≤ nuDeg n D₁ D₂ α := nuDeg_le_of_reachEq h
  by_cases h0 : nuDeg n D₁ D₂ β = 0
  · rw [dimExp_def, h0]
    simp only [Nat.cast_zero, Real.log_zero, zero_div]
    rw [dimExp_def]
    rcases Nat.eq_zero_or_pos (nuDeg n D₁ D₂ α) with ha0 | hapos
    · simp [ha0]
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hapos)) hlogn.le
  · have hpos_b : (0 : ℝ) < (nuDeg n D₁ D₂ β : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    rw [dimExp_def, dimExp_def]
    exact div_le_div_of_nonneg_right (Real.log_le_log hpos_b (by exact_mod_cast hnu)) hlogn.le

private lemma chain_structReachEq_end {k n : ℕ} (hn : 2 ≤ n)
    {D₁ D₂ : Finset (Fin k → ℤ)} (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂) :
    ∀ {p : ℕ} (γ : Fin (p + 1) → FaceCode k),
      (∀ j : Fin p, γ j.castSucc ≤ γ j.succ) →
      (∀ j : Fin p, (edgeDigit n D₁ D₂ (γ j.castSucc) (γ j.succ)).Nonempty) →
      (interDigit n D₁ D₂ (γ (Fin.last p))).Nonempty →
      structReachEq n D₁ D₂ (γ 0) (γ (Fin.last p))
  | 0, γ, _, _, _ => by
    rw [Fin.last_zero]
    exact structReachEq_refl (n := n) D₁ D₂ (γ 0)
  | p + 1, γ, hle, hG, hlast => by
    let γ' : Fin (p + 1) → FaceCode k := fun j ↦ γ j.succ
    have ih := chain_structReachEq_end hn hD₁ hD₂ γ'
      (fun j ↦ hle j.succ) (fun j ↦ hG j.succ) hlast
    have h1_ne : (interSet n D₁ D₂ (γ 1)).Nonempty :=
      interSet_nonempty_of_chain hn hD₁ hD₂ γ' rfl
        (fun j ↦ hle j.succ) (fun j ↦ hG j.succ) hlast
    have h01 : structReachEq n D₁ D₂ (γ 0) (γ 1) := by
      rcases eq_or_ne (γ 0) (γ 1) with heq | hne
      · rw [heq]; exact structReachEq_refl (n := n) D₁ D₂ (γ 1)
      · exact structReachEq_of_reach (structReach_single hne
          (structEdge_iff.mpr ⟨hle 0, hG 0, h1_ne⟩))
    exact structReachEq_trans h01 ih

theorem one_le_nuDeg_of_nonempty {k n : ℕ} (hn : 2 ≤ n) {D₁ D₂ : Finset (Fin k → ℤ)}
    (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂) {α : FaceCode k}
    (hne : (interSet n D₁ D₂ α).Nonempty) :
    1 ≤ nuDeg n D₁ D₂ α := by
  have hnot_empty : interSet n D₁ D₂ α ≠ ∅ := nonempty_iff_ne_empty.mp hne
  have hcond := (interSet_eq_empty_iff_chain_prod_eq_zero hn hD₁ hD₂ α).not.mp hnot_empty
  push Not at hcond
  obtain ⟨p, γ, h0, hle, hprod⟩ := hcond
  have hG : ∀ j : Fin p, (edgeDigit n D₁ D₂ (γ j.castSucc) (γ j.succ)).Nonempty := by
    intro j
    rw [← Finset.card_pos]
    have hj := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hprod).1 j (Finset.mem_univ j)
    omega
  have hlast : (interDigit n D₁ D₂ (γ (Fin.last p))).Nonempty := by
    rw [← Finset.card_pos]
    have hl := (mul_ne_zero_iff.mp hprod).2
    omega
  have hreach := chain_structReachEq_end hn hD₁ hD₂ γ hle hG hlast
  rw [h0] at hreach
  exact Nat.succ_le_of_lt
    (lt_of_lt_of_le (Finset.card_pos.mpr hlast) (card_interDigit_le_nuDeg hreach))

lemma dimExp_nonneg {k n : ℕ} (hn : 2 ≤ n) (D₁ D₂ : Finset (Fin k → ℤ)) (α : FaceCode k) :
    0 ≤ dimExp n D₁ D₂ α := by
  have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt
  rw [dimExp_def]
  rcases Nat.eq_zero_or_pos (nuDeg n D₁ D₂ α) with h0 | hpos
  · simp [h0]
  · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpos)) hlogn.le

private lemma interSet_nonempty_of_structReach {k n : ℕ} (hn : 2 ≤ n)
    {D₁ D₂ : Finset (Fin k → ℤ)} (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂)
    {α β : FaceCode k} (h : structReach n D₁ D₂ α β) :
    (interSet n D₁ D₂ α).Nonempty := by
  obtain ⟨p, hp, γ, h0, _, hstep⟩ := structReach_exists_chain h
  let j0 : Fin p := ⟨0, hp⟩
  have hedge := (hstep j0).2
  have hle := (structEdge_iff.mp hedge).1
  obtain ⟨g, hg⟩ := (structEdge_iff.mp hedge).2.1
  obtain ⟨y, hy⟩ := (structEdge_iff.mp hedge).2.2
  have hmem : digitSim n g y ∈ structOp n D₁ D₂ (γ j0.castSucc) (γ j0.succ)
      (interSet n D₁ D₂ (γ j0.succ)) := by
    rw [structOp_apply]
    exact mem_iUnion₂.mpr ⟨g, hg, y, hy, rfl⟩
  have hsub := structOp_interSet_subset hn hD₁ hD₂ hle hmem
  have hγ0 : j0.castSucc = 0 := rfl
  rw [hγ0, h0] at hsub
  exact ⟨digitSim n g y, hsub⟩

lemma nuDeg_eq_zero_of_empty {k n : ℕ} (hn : 2 ≤ n) {D₁ D₂ : Finset (Fin k → ℤ)}
    (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂) {α : FaceCode k}
    (he : interSet n D₁ D₂ α = ∅) :
    nuDeg n D₁ D₂ α = 0 := by
  classical
  rw [nuDeg_def]
  refine (Finset.sup_eq_zero).mpr fun β hβ ↦ ?_
  have hreachEq := (Finset.mem_filter.mp hβ).2
  rcases structReachEq_iff.mp hreachEq with rfl | hreach
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro g hg
    have hmem := fixedPoint_interDigit_mem_interSet hn hD₁ hD₂ hg
    rw [he] at hmem
    exact hmem
  · exfalso
    obtain ⟨x, hx⟩ := interSet_nonempty_of_structReach hn hD₁ hD₂ hreach
    rw [he] at hx
    exact hx

/-! ### Decomposition `eq:FviaB`, Dimension Formula, and Measure Positivity (Theorem `dimthm`) -/

/-- The union $B_{\bm{\alpha}} = \bigcup_{\bm{\beta} \succ \bm{\alpha}}
T_{\bm{\alpha}\bm{\beta}}(F_{\bm{\beta}})$ of strict-successor contributions to
$F_{\bm{\alpha}}$. -/
noncomputable def interTail {k : ℕ} (n : ℕ) (D₁ D₂ : Finset (Fin k → ℤ))
    (α : FaceCode k) : Set (EuclideanSpace ℝ (Fin k)) :=
  ⋃ (β : FaceCode k) (_ : structReach n D₁ D₂ α β),
    structOp n D₁ D₂ α β (interSet n D₁ D₂ β)

lemma interTail_def {k : ℕ} (n : ℕ) (D₁ D₂ : Finset (Fin k → ℤ)) (α : FaceCode k) :
    interTail n D₁ D₂ α =
      ⋃ (β : FaceCode k) (_ : structReach n D₁ D₂ α β),
        structOp n D₁ D₂ α β (interSet n D₁ D₂ β) := by
  unfold interTail; rfl

lemma interSet_eq_digitOp_union_interTail {k n : ℕ} (hn : 2 ≤ n)
    {D₁ D₂ : Finset (Fin k → ℤ)} (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂)
    (α : FaceCode k) :
    interSet n D₁ D₂ α =
      digitOp n (interDigit n D₁ D₂ α) (interSet n D₁ D₂ α) ∪ interTail n D₁ D₂ α := by
  rw [interTail_def]
  conv_lhs => rw [interSet_eq_self_op_union_biUnion_reach hn hD₁ hD₂ α]
  congr 1
  rw [structOp_apply, digitOp_apply, interDigit_def]

private lemma digitOp_union {k n : ℕ} (D : Finset (Fin k → ℤ))
    (A B : Set (EuclideanSpace ℝ (Fin k))) :
    digitOp n D (A ∪ B) = digitOp n D A ∪ digitOp n D B := by
  ext x
  simp only [digitOp_apply, mem_union, mem_iUnion, mem_image, exists_prop]
  constructor
  · rintro ⟨d, hd, y, hyA | hyB, rfl⟩
    · exact Or.inl ⟨d, hd, y, hyA, rfl⟩
    · exact Or.inr ⟨d, hd, y, hyB, rfl⟩
  · rintro (⟨d, hd, y, hyA, rfl⟩ | ⟨d, hd, y, hyB, rfl⟩)
    · exact ⟨d, hd, y, Or.inl hyA, rfl⟩
    · exact ⟨d, hd, y, Or.inr hyB, rfl⟩

private lemma interSet_iterate_decomp {k n : ℕ} (hn : 2 ≤ n)
    {D₁ D₂ : Finset (Fin k → ℤ)} (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂)
    (α : FaceCode k) (N : ℕ) :
    interSet n D₁ D₂ α =
      (digitOp n (interDigit n D₁ D₂ α))^[N] (interSet n D₁ D₂ α) ∪
        ⋃ m ∈ Finset.range N, (digitOp n (interDigit n D₁ D₂ α))^[m] (interTail n D₁ D₂ α) := by
  let T := digitOp n (interDigit n D₁ D₂ α)
  let F := interSet n D₁ D₂ α
  let B := interTail n D₁ D₂ α
  have hstep : F = T F ∪ B := interSet_eq_digitOp_union_interTail hn hD₁ hD₂ α
  induction N with
  | zero => simp
  | succ N ih =>
    have hunion : ∀ A B : Set (EuclideanSpace ℝ (Fin k)), T (A ∪ B) = T A ∪ T B :=
      digitOp_union (interDigit n D₁ D₂ α)
    have hnext : T^[N] F = T^[N + 1] F ∪ T^[N] B := by
      conv_lhs => rw [hstep]
      clear hstep ih
      induction N with
      | zero => simp
      | succ m ihm =>
        rw [Function.iterate_succ_apply', ihm, hunion,
          ← Function.iterate_succ_apply' T (m + 1) F, ← Function.iterate_succ_apply' T m B]
    conv_lhs => rw [ih, hnext]
    ext x
    simp only [mem_union, mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · rintro ((hx | hx) | ⟨m, hm, hxm⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨N, Nat.lt_succ_self N, hx⟩
      · exact Or.inr ⟨m, Nat.lt_succ_of_lt hm, hxm⟩
    · rintro (hx | ⟨m, hm, hxm⟩)
      · exact Or.inl (Or.inl hx)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · exact Or.inr ⟨m, hlt, hxm⟩
        · exact Or.inl (Or.inr hxm)

/-- Equation (`FviaB`, `230823.tex:607`):
$F_{\bm{\alpha}} = Q_{\bm{\alpha}} \cup \bigcup_{m=0}^\infty
T_{\bm{\alpha}\bm{\alpha}}^m(B_{\bm{\alpha}})$. -/
theorem interSet_eq_fractalCube_union_iUnion_digitOp {k n : ℕ} (hn : 2 ≤ n)
    {D₁ D₂ : Finset (Fin k → ℤ)} (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂)
    (α : FaceCode k) :
    interSet n D₁ D₂ α =
      fractalCube n (interDigit n D₁ D₂ α) ∪
        ⋃ m : ℕ, (digitOp n (interDigit n D₁ D₂ α))^[m] (interTail n D₁ D₂ α) := by
  let T := digitOp n (interDigit n D₁ D₂ α)
  let F := interSet n D₁ D₂ α
  let B := interTail n D₁ D₂ α
  have hstep : F = T F ∪ B := interSet_eq_digitOp_union_interTail hn hD₁ hD₂ α
  have hB_sub : B ⊆ F := fun x hx ↦ hstep.symm ▸ Or.inr hx
  have hTF_sub : T F ⊆ F := fun x hx ↦ hstep.symm ▸ Or.inl hx
  have hTm_sub : ∀ m : ℕ, T^[m] B ⊆ F := by
    intro m
    induction m with
    | zero => exact hB_sub
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact (digitOp_mono ih).trans hTF_sub
  refine Subset.antisymm ?_ ?_
  · intro x hx
    by_cases hex : ∃ m : ℕ, x ∈ T^[m] B
    · obtain ⟨m, hm⟩ := hex
      exact Or.inr (mem_iUnion.mpr ⟨m, hm⟩)
    · push Not at hex
      left
      rw [fractalCube_eq_iInter_digitOp hn (isDigitSet_interDigit hD₁ α)]
      refine mem_iInter.mpr fun m ↦ ?_
      have hx_iter := (interSet_iterate_decomp hn hD₁ hD₂ α m) ▸ hx
      rcases hx_iter with hxTm | hxB
      · have hF_unit : F ⊆ unitCube k :=
          (interSet_subset_left n D₁ D₂ α).trans (fractalCube_subset_unitCube hn hD₁)
        exact (digitOp_mono (D := interDigit n D₁ D₂ α)).iterate m hF_unit hxTm
      · rcases mem_iUnion₂.mp hxB with ⟨j, _, hj⟩
        exact absurd hj (hex j)
  · rintro x (hxQ | hxU)
    · exact fractalCube_interDigit_subset_interSet hn hD₁ hD₂ α hxQ
    · rcases mem_iUnion.mp hxU with ⟨m, hm⟩
      exact hTm_sub m hm
where
  interSet_subset_left {k : ℕ} (n : ℕ) (D₁ D₂ : Finset (Fin k → ℤ)) (α : FaceCode k) :
      interSet n D₁ D₂ α ⊆ fractalCube n D₁ := fun _ hx ↦ (mem_interSet_iff.mp hx).1

private noncomputable def reachCount {k : ℕ} (n : ℕ) (D₁ D₂ : Finset (Fin k → ℤ))
    (α : FaceCode k) : ℕ :=
  by
    classical
    exact (Finset.univ.filter fun β : FaceCode k ↦ structReach n D₁ D₂ α β).card

private lemma dimH_interSet_le {k n : ℕ} (hn : 2 ≤ n) {D₁ D₂ : Finset (Fin k → ℤ)}
    (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂) :
    ∀ (N : ℕ) (α : FaceCode k),
      reachCount n D₁ D₂ α = N →
      dimH (interSet n D₁ D₂ α) ≤ ENNReal.ofReal (dimExp n D₁ D₂ α) := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro α hN
    have hF_eq := interSet_eq_fractalCube_union_iUnion_digitOp hn hD₁ hD₂ α
    rw [hF_eq, dimH_union, dimH_iUnion]
    have hQ_le : dimH (fractalCube n (interDigit n D₁ D₂ α)) ≤
        ENNReal.ofReal (dimExp n D₁ D₂ α) := by
      refine (fractalCube_dimH_le hn (isDigitSet_interDigit hD₁ α)).trans ?_
      rcases Nat.eq_zero_or_pos (interDigit n D₁ D₂ α).card with h0 | hpos
      · simp [h0]
      · have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
        have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt
        have hle : (interDigit n D₁ D₂ α).card ≤ nuDeg n D₁ D₂ α :=
          card_interDigit_le_nuDeg (structReachEq_refl (n := n) D₁ D₂ α)
        refine ENNReal.ofReal_le_ofReal ?_
        rw [dimExp_def]
        exact div_le_div_of_nonneg_right
          (Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)) hlogn.le
    have hTail_le : dimH (interTail n D₁ D₂ α) ≤ ENNReal.ofReal (dimExp n D₁ D₂ α) := by
      rw [interTail_def, dimH_iUnion]
      refine iSup_le fun β ↦ ?_
      rw [dimH_iUnion]
      refine iSup_le fun hαβ ↦ ?_
      refine (dimH_structOp_le hn D₁ D₂ α β (interSet n D₁ D₂ β)).trans ?_
      let Sα := Finset.univ.filter fun γ : FaceCode k ↦ structReach n D₁ D₂ α γ
      let Sβ := Finset.univ.filter fun γ : FaceCode k ↦ structReach n D₁ D₂ β γ
      have hssub : Sβ ⊂ Sα := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_univ β, hαβ⟩, fun hmem ↦ ?_⟩
          exact structReach_irrefl β (Finset.mem_filter.mp hmem).2
        · intro γ hγ
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ γ,
            structReach_trans hαβ (Finset.mem_filter.mp hγ).2⟩
      have hcard_lt : reachCount n D₁ D₂ β < N := by
        have hα_eq : reachCount n D₁ D₂ α = Sα.card := by unfold reachCount; rfl
        have hβ_eq : reachCount n D₁ D₂ β = Sβ.card := by unfold reachCount; rfl
        rw [hβ_eq, ← hN, hα_eq]
        exact Finset.card_lt_card hssub
      exact (ih (reachCount n D₁ D₂ β) hcard_lt β rfl).trans
        (ENNReal.ofReal_le_ofReal (dimExp_le_of_reachEq hn (structReachEq_of_reach hαβ)))
    refine max_le hQ_le (iSup_le fun m ↦ ?_)
    have hm_le : ∀ m : ℕ,
        dimH ((digitOp n (interDigit n D₁ D₂ α))^[m] (interTail n D₁ D₂ α)) ≤
          dimH (interTail n D₁ D₂ α) := by
      intro m
      induction m with
      | zero => exact le_rfl
      | succ m ihm =>
        rw [Function.iterate_succ_apply']
        exact (dimH_digitOp_le hn _ _).trans ihm
    exact (hm_le m).trans hTail_le

private lemma chain_word_image_interSet_subset {k n : ℕ} (hn : 2 ≤ n)
    {D₁ D₂ : Finset (Fin k → ℤ)} (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂) :
    ∀ {p : ℕ} (γ : Fin (p + 1) → FaceCode k)
      (_ : ∀ j : Fin p, γ j.castSucc ≤ γ j.succ)
      (g : Fin p → Fin k → ℤ)
      (_ : ∀ j : Fin p, g j ∈ edgeDigit n D₁ D₂ (γ j.castSucc) (γ j.succ)),
      digitWordMap n (List.ofFn g) '' interSet n D₁ D₂ (γ (Fin.last p)) ⊆
        interSet n D₁ D₂ (γ 0)
  | 0, γ, _, _, _ => by simp
  | p + 1, γ, hle, g, hg => by
    let γ' : Fin (p + 1) → FaceCode k := fun j ↦ γ j.succ
    let g' : Fin p → Fin k → ℤ := fun j ↦ g j.succ
    have ih := chain_word_image_interSet_subset hn hD₁ hD₂ γ' (fun j ↦ hle j.succ)
      g' (fun j ↦ hg j.succ)
    rw [List.ofFn_succ, digitWordMap_cons, image_comp]
    have hstep : digitSim n (g 0) '' interSet n D₁ D₂ (γ 1) ⊆ interSet n D₁ D₂ (γ 0) := by
      refine Subset.trans ?_ (structOp_interSet_subset hn hD₁ hD₂ (hle 0))
      rw [structOp_apply]
      have h0c : (γ 0) = γ (0 : Fin (p + 1)).castSucc := rfl
      have h1s : (γ 1) = γ (0 : Fin (p + 1)).succ := rfl
      rw [h0c, h1s]
      exact fun z hz ↦ mem_iUnion₂.mpr ⟨g 0, hg 0, hz⟩
    exact (image_mono ih).trans hstep

private lemma exists_word_fractalCube_subset_interSet {k n : ℕ} (hn : 2 ≤ n)
    {D₁ D₂ : Finset (Fin k → ℤ)} (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂)
    {α β : FaceCode k} (hreach : structReachEq n D₁ D₂ α β) :
    ∃ w : List (Fin k → ℤ),
      digitWordMap n w '' fractalCube n (interDigit n D₁ D₂ β) ⊆ interSet n D₁ D₂ α := by
  rcases structReachEq_iff.mp hreach with rfl | hstrict
  · refine ⟨[], ?_⟩
    simpa using fractalCube_interDigit_subset_interSet hn hD₁ hD₂ α
  · obtain ⟨p, _, γ, h0, hlast, hstep⟩ := structReach_exists_chain hstrict
    choose g hg using fun j : Fin p ↦ (structEdge_iff.mp (hstep j).2).2.1
    refine ⟨List.ofFn g, ?_⟩
    have hQ : fractalCube n (interDigit n D₁ D₂ β) ⊆ interSet n D₁ D₂ (γ (Fin.last p)) := by
      rw [hlast]
      exact fractalCube_interDigit_subset_interSet hn hD₁ hD₂ β
    have hchain := chain_word_image_interSet_subset hn hD₁ hD₂ γ
      (fun j ↦ (structEdge_iff.mp (hstep j).2).1) g hg
    rw [h0] at hchain
    exact (image_mono hQ).trans hchain

/-- Theorem 9 (`dimthm`), Part 1: For every $\bm{\alpha} \in A_k$, the Hausdorff dimension of
$F_{\bm{\alpha}}$ equals $s(\bm{\alpha}) = \log_n \nu(\bm{\alpha})$. -/
theorem interSet_dimH {k n : ℕ} (hn : 2 ≤ n) {D₁ D₂ : Finset (Fin k → ℤ)}
    (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂) (α : FaceCode k) :
    dimH (interSet n D₁ D₂ α) = ENNReal.ofReal (dimExp n D₁ D₂ α) := by
  refine le_antisymm (dimH_interSet_le hn hD₁ hD₂ _ α rfl) ?_
  by_cases hne : (interSet n D₁ D₂ α).Nonempty
  · obtain ⟨β, hreach, hcard⟩ := exists_reachEq_card_eq_nuDeg n D₁ D₂ α
    have hnu : 1 ≤ nuDeg n D₁ D₂ α := one_le_nuDeg_of_nonempty hn hD₁ hD₂ hne
    have hGne : (interDigit n D₁ D₂ β).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w, hwsub⟩ := exists_word_fractalCube_subset_interSet hn hD₁ hD₂ hreach
    have hQ_dim : dimH (fractalCube n (interDigit n D₁ D₂ β)) =
        ENNReal.ofReal (dimExp n D₁ D₂ α) := by
      rw [fractalCube_interDigit_dimH hn hD₁ β hGne, hcard, dimExp_def]
    calc ENNReal.ofReal (dimExp n D₁ D₂ α)
        = dimH (digitWordMap n w '' fractalCube n (interDigit n D₁ D₂ β)) := by
          rw [dimH_digitWordMap_image hn w, hQ_dim]
      _ ≤ dimH (interSet n D₁ D₂ α) := dimH_mono hwsub
  · have hemp : interSet n D₁ D₂ α = ∅ := not_nonempty_iff_eq_empty.mp hne
    have hnu0 : nuDeg n D₁ D₂ α = 0 := nuDeg_eq_zero_of_empty hn hD₁ hD₂ hemp
    rw [dimExp_def, hnu0]
    simp

/-- Theorem 9 (`dimthm`), Part 2: For every nonempty intersection $F_{\bm{\alpha}}$ ($\bm{\alpha}
\in V_\Sigma$), its $s(\bm{\alpha})$-dimensional Hausdorff measure $\mu_H^{s(\bm{\alpha})}
(F_{\bm{\alpha}})$ is strictly positive. -/
theorem interSet_hausdorffMeasure_pos {k n : ℕ} (hn : 2 ≤ n) {D₁ D₂ : Finset (Fin k → ℤ)}
    (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂) {α : FaceCode k}
    (hne : (interSet n D₁ D₂ α).Nonempty) :
    0 < μH[dimExp n D₁ D₂ α] (interSet n D₁ D₂ α) := by
  obtain ⟨β, hreach, hcard⟩ := exists_reachEq_card_eq_nuDeg n D₁ D₂ α
  have hnu : 1 ≤ nuDeg n D₁ D₂ α := one_le_nuDeg_of_nonempty hn hD₁ hD₂ hne
  have hGne : (interDigit n D₁ D₂ β).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w, hwsub⟩ := exists_word_fractalCube_subset_interSet hn hD₁ hD₂ hreach
  have hs0 : 0 ≤ dimExp n D₁ D₂ α := dimExp_nonneg hn D₁ D₂ α
  have hQ_pos : 0 < μH[dimExp n D₁ D₂ α] (fractalCube n (interDigit n D₁ D₂ β)) := by
    have hm := (fractalCube_interDigit_hausdorffMeasure_pos_and_lt_top hn hD₁ β hGne).1
    rwa [hcard, ← dimExp_def] at hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hfac_pos : 0 < ENNReal.ofReal (((n : ℝ)⁻¹) ^ w.length) ^ dimExp n D₁ D₂ α := by
    refine ENNReal.rpow_pos ?_ ENNReal.ofReal_ne_top
    rw [ENNReal.ofReal_pos]
    exact pow_pos (inv_pos.mpr hn_pos) w.length
  have himg_pos :
      0 < μH[dimExp n D₁ D₂ α] (digitWordMap n w '' fractalCube n (interDigit n D₁ D₂ β)) := by
    rw [hausdorffMeasure_digitWordMap_image hn w hs0]
    exact ENNReal.mul_pos hfac_pos.ne' hQ_pos.ne'
  exact himg_pos.trans_le (measure_mono hwsub)

end

end Papers.arxiv_2410_03388
