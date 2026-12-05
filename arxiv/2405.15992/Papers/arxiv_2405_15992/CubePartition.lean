module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola B. Kovachki, Samuel Lanthaler,
   Hrushikesh Mhaskar, "Data Complexity Estimates for Operator Learning", arXiv:2405.15992 (v1),
   https://arxiv.org/abs/2405.15992. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15992.PlateauBump

/-!
# Anisotropic Sub-Box Partition of $[0, 1]^d$ for `arXiv:2405.15992v1`

This module formalizes the anisotropic sub-box partition of $[0, 1]^d$ in Appendix C.1.1
(`subsec:partition_cube`, `paper.tex` lines 992–1012):

* Given $d \ge 1$ and $N \ge 1$, `cubeCellCount hd N` constructs $M = (m + 1)^r m^{d - r}$
  pairwise disjoint open sub-boxes `openSubBox hd j` inside $(0, 1)^d$ with $N \le M \le 2 N$
  (`le_cubeCellCount`, `cubeCellCount_le_two_mul`).
* Shifted and rescaled bumps `shiftedCubeBump hd γ j` ($\phi_{\gamma,j} \in C^\infty_c$) supported
  on `openSubBox hd j`, equal to `1` on `plateauSubBox hd γ j` of Lebesgue volume $\gamma^d / M$
  (`volume_plateauSubBox`, eq. C.3), and satisfying the multi-index derivative bounds
  `abs_multiPartialDeriv_shiftedCubeBump_le` (eq. C.2) and
  `abs_multiPartialDeriv_sum_shiftedCubeBump_le`.

## Main declarations

* `Papers.«arxiv-2405.15992».cubeGridBase`, `Papers.«arxiv-2405.15992».cubeCellCount`,
  `Papers.«arxiv-2405.15992».le_cubeCellCount`,
  `Papers.«arxiv-2405.15992».cubeCellCount_le_two_mul`
* `Papers.«arxiv-2405.15992».openSubBox`, `Papers.«arxiv-2405.15992».plateauSubBox`,
  `Papers.«arxiv-2405.15992».shiftedCubeBump`
* `Papers.«arxiv-2405.15992».volume_plateauSubBox`,
  `Papers.«arxiv-2405.15992».abs_multiPartialDeriv_shiftedCubeBump_le`,
  `Papers.«arxiv-2405.15992».abs_multiPartialDeriv_sum_shiftedCubeBump_le`

## Source correspondence

* `paper.tex` (`arXiv:2405.15992v1`), Appendix C.1.1, lines
  992–1012: eqs. `eq:bound_phi_j_der` (C.2) and `eq:lp-bump` (C.3).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_15992

open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal NNReal ContDiff Topology

/-- Base subdivision integer $m = \lfloor N^{1/d} \rfloor$ for the anisotropic cube partition. -/
def cubeGridBase (d N : ℕ) : ℕ :=
  Nat.findGreatest (fun t ↦ t ^ d ≤ N) N

theorem one_le_cubeGridBase {d N : ℕ} (hN : 1 ≤ N) : 1 ≤ cubeGridBase d N :=
  Nat.le_findGreatest hN (by rw [one_pow]; exact hN)

theorem pow_cubeGridBase_le {d N : ℕ} (hN : 1 ≤ N) : (cubeGridBase d N) ^ d ≤ N :=
  Nat.findGreatest_spec (P := fun t ↦ t ^ d ≤ N) hN (by rw [one_pow]; exact hN)

theorem lt_pow_cubeGridBase_succ {d N : ℕ} (hd : 1 ≤ d) : N < (cubeGridBase d N + 1) ^ d := by
  by_cases hle : cubeGridBase d N + 1 ≤ N
  · exact Nat.lt_of_not_ge
      (Nat.findGreatest_is_greatest (P := fun t ↦ t ^ d ≤ N) (Nat.lt_succ_self _) hle)
  · push Not at hle
    exact hle.trans_le (Nat.le_self_pow (Nat.one_le_iff_ne_zero.mp hd) _)

/-- Cell count $(m + 1)^r m^{d - r}$ when splitting the first $r$ coordinates into $m + 1$
intervals and the remaining $d - r$ coordinates into $m$ intervals. -/
def cubeGridCountAt (d N r : ℕ) : ℕ :=
  (cubeGridBase d N + 1) ^ r * (cubeGridBase d N) ^ (d - r)

private lemma exists_cubeGridCountAt_ge {d : ℕ} (hd : 1 ≤ d) (N : ℕ) :
    ∃ r ≤ d, N ≤ cubeGridCountAt d N r :=
  ⟨d, le_rfl, by simp [cubeGridCountAt, (lt_pow_cubeGridBase_succ hd).le]⟩

/-- Minimal number of refined coordinates $r \in \{0, \dots, d\}$ so that
$(m + 1)^r m^{d - r} \ge N$. -/
def cubeGridSplit {d : ℕ} (hd : 1 ≤ d) (N : ℕ) : ℕ :=
  Nat.find (exists_cubeGridCountAt_ge hd N)

/-- Total number of sub-boxes $M = (m + 1)^r m^{d - r}$ in the anisotropic partition of $[0, 1]^d$.
Satisfies $N \le M \le 2 N$ for every $d \ge 1$ and $N \ge 1$. -/
def cubeCellCount {d : ℕ} (hd : 1 ≤ d) (N : ℕ) : ℕ :=
  cubeGridCountAt d N (cubeGridSplit hd N)

theorem cubeGridSplit_le {d N : ℕ} (hd : 1 ≤ d) : cubeGridSplit hd N ≤ d :=
  (Nat.find_spec (exists_cubeGridCountAt_ge hd N)).1

theorem le_cubeCellCount {d N : ℕ} (hd : 1 ≤ d) : N ≤ cubeCellCount hd N :=
  (Nat.find_spec (exists_cubeGridCountAt_ge hd N)).2

theorem cubeCellCount_le_two_mul {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) :
    cubeCellCount hd N ≤ 2 * N := by
  have hspec := Nat.find_spec (exists_cubeGridCountAt_ge hd N)
  generalize hr : Nat.find (exists_cubeGridCountAt_ge hd N) = r
  have hr_spec : r ≤ d ∧ N ≤ cubeGridCountAt d N r := hr ▸ hspec
  change cubeGridCountAt d N (Nat.find (exists_cubeGridCountAt_ge hd N)) ≤ 2 * N
  rw [hr]
  cases r with
  | zero =>
    have h0 : cubeGridCountAt d N 0 ≤ N := by simpa [cubeGridCountAt] using pow_cubeGridBase_le hN
    omega
  | succ r' =>
    have hlt_find : r' < Nat.find (exists_cubeGridCountAt_ge hd N) := by omega
    have hmin := Nat.find_min (exists_cubeGridCountAt_ge hd N) hlt_find
    have hlt : cubeGridCountAt d N r' < N := by
      by_contra hge
      push Not at hge
      exact hmin ⟨Nat.le_of_succ_le hr_spec.1, hge⟩
    set m := cubeGridBase d N
    have hm1 : 1 ≤ m := one_le_cubeGridBase hN
    have hrel : m * cubeGridCountAt d N (r' + 1) = (m + 1) * cubeGridCountAt d N r' := by
      have hd_sub : d - r' = (d - (r' + 1)) + 1 := by omega
      simp only [cubeGridCountAt, m, hd_sub, pow_succ]
      ring
    have hmul : m * cubeGridCountAt d N (r' + 1) ≤ m * (2 * N) := by
      calc
        m * cubeGridCountAt d N (r' + 1) = (m + 1) * cubeGridCountAt d N r' := hrel
        _ ≤ (2 * m) * cubeGridCountAt d N r' := Nat.mul_le_mul_right _ (by omega)
        _ ≤ (2 * m) * N := Nat.mul_le_mul_left _ hlt.le
        _ = m * (2 * N) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hm1

/-- Subdivision count $s_i \in \{m, m + 1\}$ along coordinate $i \in \{0, \dots, d - 1\}$. -/
def cubeGridSide {d : ℕ} (hd : 1 ≤ d) (N : ℕ) (i : Fin d) : ℕ :=
  if i.1 < cubeGridSplit hd N then cubeGridBase d N + 1 else cubeGridBase d N

theorem one_le_cubeGridSide {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) (i : Fin d) :
    1 ≤ cubeGridSide hd N i := by
  simp only [cubeGridSide]
  split_ifs
  · omega
  · exact one_le_cubeGridBase hN

theorem cubeGridSide_cast_le {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) (i : Fin d) :
    (cubeGridSide hd N i : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
  have hm_pow : ((cubeGridBase d N : ℝ)) ^ d ≤ (N : ℝ) := by
    exact_mod_cast pow_cubeGridBase_le (d := d) hN
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm_le : (cubeGridBase d N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
    have h1 : (((cubeGridBase d N : ℝ)) ^ d) ^ ((1 : ℝ) / (d : ℝ)) ≤
        (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hm_pow (by positivity)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hd_pos.ne', Real.rpow_one] at h1
  have h1_le : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast hN) (by positivity)
  have hside_le : cubeGridSide hd N i ≤ cubeGridBase d N + 1 := by
    simp only [cubeGridSide]
    split_ifs <;> omega
  calc
    (cubeGridSide hd N i : ℝ) ≤ (cubeGridBase d N : ℝ) + 1 := by exact_mod_cast hside_le
    _ ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by linarith

theorem prod_cubeGridSide {d N : ℕ} (hd : 1 ≤ d) :
    ∏ i : Fin d, cubeGridSide hd N i = cubeCellCount hd N := by
  set r := cubeGridSplit hd N
  have hr : r ≤ d := cubeGridSplit_le hd
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin d ↦ i.1 < r)]
  have hcard1 : (Finset.univ.filter fun i : Fin d ↦ i.1 < r).card = r := by
    have heq : (Finset.univ.filter fun i : Fin d ↦ i.1 < r) =
        (Finset.univ : Finset (Fin r)).map ⟨Fin.castLE hr, Fin.castLE_injective hr⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
    rw [heq, Finset.card_map, Finset.card_fin]
  have hcard2 : (Finset.univ.filter fun i : Fin d ↦ ¬ i.1 < r).card = d - r := by
    have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun i : Fin d ↦ i.1 < r)
    rw [hcard1, Finset.card_fin] at htot
    omega
  have hp1 : (∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < r), cubeGridSide hd N i) =
      (cubeGridBase d N + 1) ^ r := by
    calc
      (∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < r), cubeGridSide hd N i)
        = ∏ _i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < r), (cubeGridBase d N + 1) := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hlt : i.1 < r := (Finset.mem_filter.mp hi).2
          simp [cubeGridSide, r, hlt]
      _ = (cubeGridBase d N + 1) ^ r := by rw [Finset.prod_const, hcard1]
  have hp2 : (∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ i.1 < r), cubeGridSide hd N i) =
      (cubeGridBase d N) ^ (d - r) := by
    calc
      (∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ i.1 < r), cubeGridSide hd N i)
        = ∏ _i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ i.1 < r), cubeGridBase d N := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hge : ¬ i.1 < r := (Finset.mem_filter.mp hi).2
          simp [cubeGridSide, r, hge]
      _ = (cubeGridBase d N) ^ (d - r) := by rw [Finset.prod_const, hcard2]
  rw [hp1, hp2]
  rfl

/-- Bijection between `Fin (cubeCellCount hd N)` and multi-grid cell coordinates
`∀ i : Fin d, Fin (cubeGridSide hd N i)`. -/
def cubeCellCoords {d N : ℕ} (hd : 1 ≤ d) :
    Fin (cubeCellCount hd N) ≃ ∀ i : Fin d, Fin (cubeGridSide hd N i) :=
  (finCongr (by simp [prod_cubeGridSide hd])).trans
    (Fintype.equivFin (∀ i : Fin d, Fin (cubeGridSide hd N i))).symm

/-- Open $j$-th sub-box $\prod_{i=1}^d \left(\frac{c_{j,i}}{s_i}, \frac{c_{j,i} + 1}{s_i}\right)
\subseteq (0, 1)^d$. -/
def openSubBox {d N : ℕ} (hd : 1 ≤ d) (j : Fin (cubeCellCount hd N)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Ioo
    (((cubeCellCoords hd j i : ℕ) : ℝ) / (cubeGridSide hd N i : ℝ))
    ((((cubeCellCoords hd j i : ℕ) : ℝ) + 1) / (cubeGridSide hd N i : ℝ))}

theorem mem_openSubBox_iff {d N : ℕ} {hd : 1 ≤ d} {j : Fin (cubeCellCount hd N)}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ openSubBox hd j ↔ ∀ i : Fin d, x i ∈ Set.Ioo
      (((cubeCellCoords hd j i : ℕ) : ℝ) / (cubeGridSide hd N i : ℝ))
      ((((cubeCellCoords hd j i : ℕ) : ℝ) + 1) / (cubeGridSide hd N i : ℝ)) := by rfl

/-- Plateau core $\prod_{i=1}^d \left[\frac{c_{j,i} + (1 - \gamma)/2}{s_i},
\frac{c_{j,i} + (1 + \gamma)/2}{s_i}\right]$ inside `openSubBox`. -/
def plateauSubBox {d N : ℕ} (hd : 1 ≤ d) (γ : ℝ) (j : Fin (cubeCellCount hd N)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc
    ((((cubeCellCoords hd j i : ℕ) : ℝ) + (1 - γ) / 2) / (cubeGridSide hd N i : ℝ))
    ((((cubeCellCoords hd j i : ℕ) : ℝ) + (1 + γ) / 2) / (cubeGridSide hd N i : ℝ))}

theorem mem_plateauSubBox_iff {d N : ℕ} {hd : 1 ≤ d} {γ : ℝ} {j : Fin (cubeCellCount hd N)}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ plateauSubBox hd γ j ↔ ∀ i : Fin d, x i ∈ Set.Icc
      ((((cubeCellCoords hd j i : ℕ) : ℝ) + (1 - γ) / 2) / (cubeGridSide hd N i : ℝ))
      ((((cubeCellCoords hd j i : ℕ) : ℝ) + (1 + γ) / 2) / (cubeGridSide hd N i : ℝ)) := by rfl

/-- 1D rescaled and shifted factor $\sigma_\gamma(s_i t - c_{j,i})$ of `shiftedCubeBump`. -/
def shiftedBumpFactor {d N : ℕ} (hd : 1 ≤ d) (γ : ℝ) (j : Fin (cubeCellCount hd N))
    (i : Fin d) (t : ℝ) : ℝ :=
  plateauBump γ ((cubeGridSide hd N i : ℝ) * t - ((cubeCellCoords hd j i : ℕ) : ℝ))

theorem shiftedBumpFactor_def {d N : ℕ} (hd : 1 ≤ d) (γ : ℝ) (j : Fin (cubeCellCount hd N))
    (i : Fin d) (t : ℝ) :
    shiftedBumpFactor hd γ j i t =
      plateauBump γ ((cubeGridSide hd N i : ℝ) * t - ((cubeCellCoords hd j i : ℕ) : ℝ)) := by rfl

/-- Shifted and rescaled bump $\phi_{\gamma,j} \in C^\infty_c(\mathbb{R}^d)$ supported on the
$j$-th sub-box. -/
def shiftedCubeBump {d N : ℕ} (hd : 1 ≤ d) (γ : ℝ) (j : Fin (cubeCellCount hd N))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, shiftedBumpFactor hd γ j i (x i)

theorem shiftedCubeBump_def {d N : ℕ} (hd : 1 ≤ d) (γ : ℝ) (j : Fin (cubeCellCount hd N))
    (x : EuclideanSpace ℝ (Fin d)) :
    shiftedCubeBump hd γ j x = ∏ i : Fin d, shiftedBumpFactor hd γ j i (x i) := by rfl

theorem contDiff_shiftedBumpFactor {d N : ℕ} (hd : 1 ≤ d) (γ : ℝ)
    (j : Fin (cubeCellCount hd N)) (i : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (shiftedBumpFactor hd γ j i) :=
  (contDiff_plateauBump γ).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private lemma contDiff_finset_prod {ι : Type*} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞} (s : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem contDiff_shiftedCubeBump {d N : ℕ} (hd : 1 ≤ d) (γ : ℝ)
    (j : Fin (cubeCellCount hd N)) {n : ℕ∞} :
    ContDiff ℝ n (shiftedCubeBump hd γ j) := by
  refine contDiff_finset_prod Finset.univ fun i _ ↦ ?_
  exact ((contDiff_shiftedBumpFactor hd γ j i).of_le (by simp)).comp
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

theorem shiftedCubeBump_nonneg {d N : ℕ} (hd : 1 ≤ d) (γ : ℝ)
    (j : Fin (cubeCellCount hd N)) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ shiftedCubeBump hd γ j x :=
  Finset.prod_nonneg fun _ _ ↦ plateauBump_nonneg _ _

theorem shiftedCubeBump_le_one {d N : ℕ} (hd : 1 ≤ d) (γ : ℝ)
    (j : Fin (cubeCellCount hd N)) (x : EuclideanSpace ℝ (Fin d)) :
    shiftedCubeBump hd γ j x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ ↦ plateauBump_nonneg _ _) fun _ _ ↦ plateauBump_le_one _ _

theorem openSubBox_subset_unitOpenCube {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (j : Fin (cubeCellCount hd N)) :
    openSubBox hd j ⊆ (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) := by
  intro x hx
  rw [SetLike.mem_coe, mem_unitOpenCube]
  intro i
  have hs : (0 : ℝ) < cubeGridSide hd N i := Nat.cast_pos.mpr (one_le_cubeGridSide hd hN i)
  have hc_lt : ((cubeCellCoords hd j i : ℕ) : ℝ) + 1 ≤ (cubeGridSide hd N i : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (cubeCellCoords hd j i).2
  refine ⟨(div_nonneg (Nat.cast_nonneg _) hs.le).trans_lt (hx i).1, (hx i).2.trans_le ?_⟩
  exact (div_le_one hs).mpr hc_lt

theorem pairwise_disjoint_openSubBox {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) :
    Pairwise fun j j' : Fin (cubeCellCount hd N) ↦
      Disjoint (openSubBox hd j) (openSubBox hd j') := by
  intro j j' hne
  rw [Set.disjoint_left]
  intro x hxj hxj'
  apply hne
  apply (cubeCellCoords hd).injective
  ext i
  have hs : (0 : ℝ) < cubeGridSide hd N i := Nat.cast_pos.mpr (one_le_cubeGridSide hd hN i)
  have h1 := hxj i
  have h2 := hxj' i
  have hlt1 : ((cubeCellCoords hd j i : ℕ) : ℝ) < ((cubeCellCoords hd j' i : ℕ) : ℝ) + 1 := by
    have := h1.1.trans h2.2
    rwa [div_lt_div_iff_of_pos_right hs] at this
  have hlt2 : ((cubeCellCoords hd j' i : ℕ) : ℝ) < ((cubeCellCoords hd j i : ℕ) : ℝ) + 1 := by
    have := h2.1.trans h1.2
    rwa [div_lt_div_iff_of_pos_right hs] at this
  have hn1 : (cubeCellCoords hd j i : ℕ) < (cubeCellCoords hd j' i : ℕ) + 1 := by
    exact_mod_cast hlt1
  have hn2 : (cubeCellCoords hd j' i : ℕ) < (cubeCellCoords hd j i : ℕ) + 1 := by
    exact_mod_cast hlt2
  omega

theorem plateauSubBox_subset_openSubBox {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {γ : ℝ} (hγ1 : γ < 1) (j : Fin (cubeCellCount hd N)) :
    plateauSubBox hd γ j ⊆ openSubBox hd j := by
  intro x hx i
  have hs : (0 : ℝ) < cubeGridSide hd N i := Nat.cast_pos.mpr (one_le_cubeGridSide hd hN i)
  refine ⟨?_, ?_⟩
  · exact (div_lt_div_of_pos_right (by linarith) hs).trans_le (hx i).1
  · exact (hx i).2.trans_lt (div_lt_div_of_pos_right (by linarith) hs)

theorem shiftedCubeBump_eq_one_of_mem_plateauSubBox {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {γ : ℝ} (hγ1 : γ < 1) (j : Fin (cubeCellCount hd N)) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ plateauSubBox hd γ j) :
    shiftedCubeBump hd γ j x = 1 := by
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have hs : (0 : ℝ) < cubeGridSide hd N i := Nat.cast_pos.mpr (one_le_cubeGridSide hd hN i)
  have hi := hx i
  have hlo : (1 - γ) / 2 ≤
      (cubeGridSide hd N i : ℝ) * x i - ((cubeCellCoords hd j i : ℕ) : ℝ) := by
    have hmul := (div_le_iff₀ hs).mp hi.1
    linarith
  have hhi : (cubeGridSide hd N i : ℝ) * x i - ((cubeCellCoords hd j i : ℕ) : ℝ) ≤
      (1 + γ) / 2 := by
    have hmul := (le_div_iff₀ hs).mp hi.2
    linarith
  exact plateauBump_eq_one_of_mem_Icc hγ1 ⟨hlo, hhi⟩

theorem iteratedDeriv_shiftedBumpFactor_eq_zero_of_notMem {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {γ : ℝ} (hγ1 : γ < 1) (j : Fin (cubeCellCount hd N)) (i : Fin d) (ℓ : ℕ) {t : ℝ}
    (ht : t ∉ Set.Ioo (((cubeCellCoords hd j i : ℕ) : ℝ) / (cubeGridSide hd N i : ℝ))
      ((((cubeCellCoords hd j i : ℕ) : ℝ) + 1) / (cubeGridSide hd N i : ℝ))) :
    iteratedDeriv ℓ (shiftedBumpFactor hd γ j i) t = 0 := by
  have hs : (0 : ℝ) < cubeGridSide hd N i := Nat.cast_pos.mpr (one_le_cubeGridSide hd hN i)
  let g : ℝ → ℝ := fun z ↦ plateauBump γ (z - ((cubeCellCoords hd j i : ℕ) : ℝ))
  have hder : iteratedDeriv ℓ (shiftedBumpFactor hd γ j i) t =
      (cubeGridSide hd N i : ℝ) ^ ℓ *
        iteratedDeriv ℓ (plateauBump γ)
          ((cubeGridSide hd N i : ℝ) * t - ((cubeCellCoords hd j i : ℕ) : ℝ)) := by
    have h1 : iteratedDeriv ℓ (fun s : ℝ ↦ g ((cubeGridSide hd N i : ℝ) * s)) t =
        (cubeGridSide hd N i : ℝ) ^ ℓ * iteratedDeriv ℓ g ((cubeGridSide hd N i : ℝ) * t) := by
      simpa [smul_eq_mul] using congrFun (TauCeti.iteratedDeriv_comp_mul_left
        ℓ (cubeGridSide hd N i : ℝ) g) t
    have h2 : iteratedDeriv ℓ g ((cubeGridSide hd N i : ℝ) * t) =
        iteratedDeriv ℓ (plateauBump γ)
          ((cubeGridSide hd N i : ℝ) * t - ((cubeCellCoords hd j i : ℕ) : ℝ)) :=
      congrFun (iteratedDeriv_comp_sub_const ℓ (plateauBump γ)
        ((cubeCellCoords hd j i : ℕ) : ℝ)) _
    exact h1.trans (by rw [h2])
  have hnot : (cubeGridSide hd N i : ℝ) * t - ((cubeCellCoords hd j i : ℕ) : ℝ) ∉
      Set.Ioo (0 : ℝ) 1 := by
    intro hmem
    refine ht ⟨?_, ?_⟩
    · rw [div_lt_iff₀ hs]
      linarith [hmem.1]
    · rw [lt_div_iff₀ hs]
      linarith [hmem.2]
  rw [hder, iteratedDeriv_plateauBump_eq_zero_of_notMem_Ioo hγ1 ℓ hnot, mul_zero]

theorem multiPartialDeriv_shiftedCubeBump_eq_zero_of_notMem {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {γ : ℝ} (hγ1 : γ < 1) (j : Fin (cubeCellCount hd N)) (ν : Fin d → ℕ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ openSubBox hd j) :
    multiPartialDeriv ν (shiftedCubeBump hd γ j) x = 0 := by
  have hex : ∃ i₀ : Fin d, x i₀ ∉ Set.Ioo
      (((cubeCellCoords hd j i₀ : ℕ) : ℝ) / (cubeGridSide hd N i₀ : ℝ))
      ((((cubeCellCoords hd j i₀ : ℕ) : ℝ) + 1) / (cubeGridSide hd N i₀ : ℝ)) := by
    by_contra! hall
    exact hx hall
  obtain ⟨i₀, hi₀⟩ := hex
  change multiPartialDeriv ν (fun y ↦ ∏ i : Fin d, shiftedBumpFactor hd γ j i (y i)) x = 0
  rw [multiPartialDeriv_sepProd]
  exact Finset.prod_eq_zero (Finset.mem_univ i₀)
    (iteratedDeriv_shiftedBumpFactor_eq_zero_of_notMem hd hN hγ1 j i₀ (ν i₀) hi₀)

theorem shiftedCubeBump_eq_zero_of_notMem {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {γ : ℝ} (hγ1 : γ < 1) (j : Fin (cubeCellCount hd N))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ openSubBox hd j) :
    shiftedCubeBump hd γ j x = 0 := by
  simpa [multiPartialDeriv_zero] using
    multiPartialDeriv_shiftedCubeBump_eq_zero_of_notMem hd hN hγ1 j 0 hx

theorem measurableSet_openSubBox {d N : ℕ} (hd : 1 ≤ d) (j : Fin (cubeCellCount hd N)) :
    MeasurableSet (openSubBox hd j) := by
  have heq : openSubBox hd j = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹'
      Set.Ioo (((cubeCellCoords hd j i : ℕ) : ℝ) / (cubeGridSide hd N i : ℝ))
        ((((cubeCellCoords hd j i : ℕ) : ℝ) + 1) / (cubeGridSide hd N i : ℝ)) := by
    ext x; simp [openSubBox]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ioo.preimage (PiLp.continuous_apply 2 _ i).measurable

theorem measurableSet_plateauSubBox {d N : ℕ} (hd : 1 ≤ d) (γ : ℝ)
    (j : Fin (cubeCellCount hd N)) :
    MeasurableSet (plateauSubBox hd γ j) := by
  have heq : plateauSubBox hd γ j = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹'
      Set.Icc ((((cubeCellCoords hd j i : ℕ) : ℝ) + (1 - γ) / 2) / (cubeGridSide hd N i : ℝ))
        ((((cubeCellCoords hd j i : ℕ) : ℝ) + (1 + γ) / 2) / (cubeGridSide hd N i : ℝ)) := by
    ext x; simp [plateauSubBox]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ i).measurable

theorem volume_openSubBox {d N : ℕ} (hd : 1 ≤ d) (j : Fin (cubeCellCount hd N)) :
    volume (openSubBox hd j) = ENNReal.ofReal (1 / (cubeCellCount hd N : ℝ)) := by
  rw [openSubBox, volume_euclidean_pi _ fun _ ↦ measurableSet_Ioo]
  have hprod : (∏ i : Fin d, volume (Set.Ioo
      (((cubeCellCoords hd j i : ℕ) : ℝ) / (cubeGridSide hd N i : ℝ))
      ((((cubeCellCoords hd j i : ℕ) : ℝ) + 1) / (cubeGridSide hd N i : ℝ)))) =
      ∏ i : Fin d, ENNReal.ofReal (1 / (cubeGridSide hd N i : ℝ)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Real.volume_Ioo]
    congr 1
    ring
  rw [hprod, ← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by positivity]
  congr 1
  rw [Finset.prod_div_distrib, Finset.prod_const_one, ← Nat.cast_prod, prod_cubeGridSide hd]

/-- Plateau volume $\mathrm{vol}(\{\phi_{\gamma,j} = 1\}) = \gamma^d / M$. -/
theorem volume_plateauSubBox {d N : ℕ} (hd : 1 ≤ d)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (j : Fin (cubeCellCount hd N)) :
    volume (plateauSubBox hd γ j) = ENNReal.ofReal (γ ^ d / (cubeCellCount hd N : ℝ)) := by
  rw [plateauSubBox, volume_euclidean_pi _ fun _ ↦ measurableSet_Icc]
  have hprod : (∏ i : Fin d, volume (Set.Icc
      ((((cubeCellCoords hd j i : ℕ) : ℝ) + (1 - γ) / 2) / (cubeGridSide hd N i : ℝ))
      ((((cubeCellCoords hd j i : ℕ) : ℝ) + (1 + γ) / 2) / (cubeGridSide hd N i : ℝ)))) =
      ∏ i : Fin d, ENNReal.ofReal (γ / (cubeGridSide hd N i : ℝ)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Real.volume_Icc]
    congr 1
    ring
  rw [hprod, ← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ div_nonneg hγ0 (Nat.cast_nonneg _)]
  congr 1
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin, ← Nat.cast_prod,
    prod_cubeGridSide hd]

/-- Derivative bound for shifted bumps:
$|D^\nu \phi_{\gamma,j}(x)| \le \Gamma(k) (2 N^{1/d})^{k} / (1 - \gamma)^k$ for all
$|\nu|_1 \le k$. -/
theorem abs_multiPartialDeriv_shiftedCubeBump_le {d N k : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (j : Fin (cubeCellCount hd N))
    {ν : Fin d → ℕ} (hν : ν ∈ multiIndexFinset d k) (x : EuclideanSpace ℝ (Fin d)) :
    |multiPartialDeriv ν (shiftedCubeBump hd γ j) x| ≤
      cubeBumpConst k * (2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ k / (1 - γ) ^ k := by
  change |multiPartialDeriv ν (fun y ↦ ∏ i : Fin d, shiftedBumpFactor hd γ j i (y i)) x| ≤ _
  rw [multiPartialDeriv_sepProd, Finset.abs_prod]
  let S : ℝ := 2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hS1 : 1 ≤ S := by
    have : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast hN) (by positivity)
    linarith
  have h1m : 0 < 1 - γ := sub_pos.mpr hγ1
  have hfactor : ∀ i : Fin d, |iteratedDeriv (ν i) (shiftedBumpFactor hd γ j i) (x i)| ≤
      S ^ (ν i) * (if ν i = 0 then (1 : ℝ) else plateauBumpBeta (ν i) / (1 - γ) ^ (ν i)) := by
    intro i
    let g : ℝ → ℝ := fun z ↦ plateauBump γ (z - ((cubeCellCoords hd j i : ℕ) : ℝ))
    have hder : iteratedDeriv (ν i) (shiftedBumpFactor hd γ j i) (x i) =
        (cubeGridSide hd N i : ℝ) ^ (ν i) *
          iteratedDeriv (ν i) (plateauBump γ)
            ((cubeGridSide hd N i : ℝ) * x i - ((cubeCellCoords hd j i : ℕ) : ℝ)) := by
      have h1 : iteratedDeriv (ν i) (fun s : ℝ ↦ g ((cubeGridSide hd N i : ℝ) * s)) (x i) =
          (cubeGridSide hd N i : ℝ) ^ (ν i) *
            iteratedDeriv (ν i) g ((cubeGridSide hd N i : ℝ) * x i) := by
        simpa [smul_eq_mul] using congrFun (TauCeti.iteratedDeriv_comp_mul_left
          (ν i) (cubeGridSide hd N i : ℝ) g) (x i)
      have h2 : iteratedDeriv (ν i) g ((cubeGridSide hd N i : ℝ) * x i) =
          iteratedDeriv (ν i) (plateauBump γ)
            ((cubeGridSide hd N i : ℝ) * x i - ((cubeCellCoords hd j i : ℕ) : ℝ)) :=
        congrFun (iteratedDeriv_comp_sub_const (ν i) (plateauBump γ)
          ((cubeCellCoords hd j i : ℕ) : ℝ)) _
      exact h1.trans (by rw [h2])
    rw [hder, abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
    have hside : (cubeGridSide hd N i : ℝ) ^ (ν i) ≤ S ^ (ν i) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (cubeGridSide_cast_le hd hN i) (ν i)
    refine mul_le_mul hside ?_ (abs_nonneg _) (pow_nonneg (zero_le_one.trans hS1) _)
    by_cases h0 : ν i = 0
    · simp [h0, abs_of_nonneg (plateauBump_nonneg _ _), plateauBump_le_one _ _]
    · simp only [h0, ↓reduceIte]
      exact abs_iteratedDeriv_plateauBump_le hγ0 hγ1 (ν i) _
  have hlen : multiIndexLen ν ≤ k := mem_multiIndexFinset_iff.mp hν
  have hlen_sum : ∑ i : Fin d, ν i ≤ k := by rwa [← multiIndexLen_def]
  calc
    (∏ i : Fin d, |iteratedDeriv (ν i) (shiftedBumpFactor hd γ j i) (x i)|)
      ≤ ∏ i : Fin d, (S ^ (ν i) *
          (if ν i = 0 then (1 : ℝ) else plateauBumpBeta (ν i) / (1 - γ) ^ (ν i))) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hfactor i
    _ = (∏ i : Fin d, S ^ (ν i)) *
          ∏ i : Fin d, (if ν i = 0 then (1 : ℝ) else plateauBumpBeta (ν i) / (1 - γ) ^ (ν i)) :=
        Finset.prod_mul_distrib
    _ ≤ S ^ k * (cubeBumpConst k / (1 - γ) ^ k) := by
        rw [Finset.prod_pow_eq_pow_sum]
        refine mul_le_mul (pow_le_pow_right₀ hS1 hlen_sum)
          (prod_plateauBumpBeta_div_le hγ0 hγ1 hlen) ?_ (pow_nonneg (zero_le_one.trans hS1) _)
        refine Finset.prod_nonneg fun i _ ↦ ?_
        by_cases h0 : ν i = 0
        · simp [h0]
        · simp only [h0, ↓reduceIte]
          exact div_nonneg (plateauBumpBeta_pos _).le (pow_nonneg h1m.le _)
    _ = cubeBumpConst k * S ^ k / (1 - γ) ^ k := by ring

/-- Pointwise derivative formula and disjoint-support bound for linear combinations
$\sum_j \alpha_j \phi_{\gamma,j}$. -/
theorem multiPartialDeriv_sum_shiftedCubeBump {d N : ℕ} (hd : 1 ≤ d) (γ : ℝ)
    (α : Fin (cubeCellCount hd N) → ℝ) (ν : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    multiPartialDeriv ν
        (fun y ↦ ∑ j : Fin (cubeCellCount hd N), α j * shiftedCubeBump hd γ j y) x =
      ∑ j : Fin (cubeCellCount hd N), α j * multiPartialDeriv ν (shiftedCubeBump hd γ j) x := by
  have heq := multiPartialDeriv_sum_sepProd Finset.univ α (fun j i ↦ shiftedBumpFactor hd γ j i)
    (fun j _ i ↦ contDiff_shiftedBumpFactor hd γ j i) ν x
  refine heq.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  congr 1
  exact (multiPartialDeriv_sepProd ν (fun i ↦ shiftedBumpFactor hd γ j i) x).symm

theorem abs_multiPartialDeriv_sum_shiftedCubeBump_le {d N k : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {α : Fin (cubeCellCount hd N) → ℝ} {A : ℝ}
    (hA0 : 0 ≤ A) (hα : ∀ j : Fin (cubeCellCount hd N), |α j| ≤ A)
    {ν : Fin d → ℕ} (hν : ν ∈ multiIndexFinset d k) (x : EuclideanSpace ℝ (Fin d)) :
    |multiPartialDeriv ν
        (fun y ↦ ∑ j : Fin (cubeCellCount hd N), α j * shiftedCubeBump hd γ j y) x| ≤
      A * (cubeBumpConst k * (2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ k / (1 - γ) ^ k) := by
  rw [multiPartialDeriv_sum_shiftedCubeBump]
  by_cases hex : ∃ j₀ : Fin (cubeCellCount hd N), x ∈ openSubBox hd j₀
  · obtain ⟨j₀, hj₀⟩ := hex
    have hsingle : (∑ j : Fin (cubeCellCount hd N),
        α j * multiPartialDeriv ν (shiftedCubeBump hd γ j) x) =
        α j₀ * multiPartialDeriv ν (shiftedCubeBump hd γ j₀) x := by
      refine Finset.sum_eq_single j₀ (fun j _ hjne ↦ ?_)
        (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)
      have hx_not : x ∉ openSubBox hd j :=
        Set.disjoint_left.mp (pairwise_disjoint_openSubBox hd hN hjne.symm) hj₀
      rw [multiPartialDeriv_shiftedCubeBump_eq_zero_of_notMem hd hN hγ1 j ν hx_not, mul_zero]
    rw [hsingle, abs_mul]
    exact mul_le_mul (hα j₀)
      (abs_multiPartialDeriv_shiftedCubeBump_le hd hN hγ0 hγ1 j₀ hν x) (abs_nonneg _) hA0
  · push Not at hex
    have hzero : (∑ j : Fin (cubeCellCount hd N),
        α j * multiPartialDeriv ν (shiftedCubeBump hd γ j) x) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [multiPartialDeriv_shiftedCubeBump_eq_zero_of_notMem hd hN hγ1 j ν (hex j), mul_zero]
    rw [hzero, abs_zero]
    have := cubeBumpConst_pos k
    have : 0 < 1 - γ := sub_pos.mpr hγ1
    positivity

end Papers.arxiv_2405_15992

end
