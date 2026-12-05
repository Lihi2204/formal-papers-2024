module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan John Gerrard, Kohei Motegi, Kazumitsu
   Sakai, "Higher rank elliptic partition functions and multisymmetric elliptic functions",
   arXiv:2412.13561 (v1), https://arxiv.org/abs/2412.13561, DOI:
   https://doi.org/10.1016/j.nuclphysb.2025.116805. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coordinate Systems, Foda--Manabe Labels, and Dynamical Symbols

Multi-layer coordinate intervals, naive vs. Foda--Manabe labellings, induced label tuples, merged
spectral sequences, counting symbols, and shifted dynamical parameters for $\mathfrak{gl}_{M+1}$.

## Main declarations

* `Papers.arxiv_2412_13561.hatI`, `Papers.arxiv_2412_13561.coordLayer`,
  `Papers.arxiv_2412_13561.globalColor`: coordinate intervals $\widehat{\boldsymbol{I}}^{(p)}$
  and layer/site coordinate maps (Section 2.2, eq. (3)).
* `Papers.arxiv_2412_13561.fodaManabeSet`, `Papers.arxiv_2412_13561.IsFodaManabeLabel`,
  `Papers.arxiv_2412_13561.colorOfLabel`, `Papers.arxiv_2412_13561.inducedSet`,
  `Papers.arxiv_2412_13561.elemI`, `Papers.arxiv_2412_13561.elemTildeI`: Foda--Manabe label
  bijection and induced sets $\widetilde{\boldsymbol{I}}^{(p)}$ (Section 2.2).
* `Papers.arxiv_2412_13561.mergedVar`, `Papers.arxiv_2412_13561.colorCount`,
  `Papers.arxiv_2412_13561.shiftedLambda`: merged sequences (eq. (6)), counting symbols
  $C^{(p)}(r, l)$ (eq. (20)), and shifted parameters $\lambda^{[p]}$ (eq. (19)).
-/

public section
open scoped BigOperators
namespace Papers.arxiv_2412_13561

private theorem sum_ite_eq_of_fin {α : Type*} [AddCommMonoid α] {n : ℕ} (q : Fin n)
    (g : Fin n → α) : (∑ a : Fin n, if a = q then g a else 0) = g q := by
  rw [Finset.sum_eq_single q (fun a _ ha ↦ by simp [ha]) (fun hq ↦ absurd (Finset.mem_univ q) hq)]
  simp
private theorem sum_castSucc_le_split {α : Type*} [AddCommMonoid α] {m : ℕ} (g : Fin m → α)
    (q : Fin m) : (∑ a : Fin m, if q.castSucc ≤ a.castSucc then g a else 0) =
      (∑ a : Fin m, if q.succ ≤ a.castSucc then g a else 0) + g q := by
  have hsplit : ∀ a : Fin m, (if q.castSucc ≤ a.castSucc then g a else 0) =
      (if q.succ ≤ a.castSucc then g a else 0) + (if a = q then g a else 0) := fun a ↦ by
    by_cases haq : a = q
    · subst haq; simp
    · have hiff : q.castSucc ≤ a.castSucc ↔ q.succ ≤ a.castSucc := by
        simp only [← Fin.val_fin_le, Fin.val_castSucc, Fin.val_succ]
        have := fun h ↦ haq (Fin.ext h); omega
      simp [haq, hiff]
  simp_rw [hsplit]; rw [Finset.sum_add_distrib, sum_ite_eq_of_fin]
private theorem card_filter_val_lt {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun a : Fin n ↦ a.1 < k).card = k := by
  have heq : (Finset.univ.filter fun a : Fin n ↦ a.1 < k).image Fin.val = Finset.range k := by
    ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨⟨x, lt_of_lt_of_le hx hk⟩, hx, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Finset.card_range]
private theorem fin_downward_closed_eq_filter {n : ℕ} {S : Finset (Fin n)}
    (hdown : ∀ a b : Fin n, a ≤ b → b ∈ S → a ∈ S) :
    S = Finset.univ.filter fun a : Fin n ↦ a.1 < S.card := by
  have hScard : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [card_filter_val_lt hScard])
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra hge; push Not at hge
  have hsub : (Finset.univ.filter fun a : Fin n ↦ a.1 < S.card + 1) ⊆ S := fun a ha ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact hdown a x (Fin.le_iff_val_le_val.mpr (by omega)) hx
  have hle := Finset.card_le_card hsub; have := x.2
  rw [card_filter_val_lt (by omega)] at hle; omega
private theorem dep_fin_apply_eq {m : ℕ} {L : Fin m → ℕ} {α : Type*}
    (f : (q : Fin m) → Fin (L q) → α) {q₁ q₂ : Fin m} {i₁ : Fin (L q₁)} {i₂ : Fin (L q₂)}
    (hq : q₁ = q₂) (hi : i₁.1 = i₂.1) : f q₁ i₁ = f q₂ i₂ := by subst hq; congr 1; ext; exact hi

/-! ### 1. Multi-layer coordinate ranges and site lookups -/
section Coordinates
variable {m : ℕ}

/-- Cumulative left-site offset $\sum_{q < p} L_q^{\mathrm{I}}$ preceding layer $p$. -/
def leftOffset (L_I : Fin m → ℕ) (p : Fin (m + 1)) : ℕ :=
  ∑ q : Fin m, if q.castSucc < p then L_I q else 0
theorem leftOffset_def (L_I : Fin m → ℕ) (p : Fin (m + 1)) :
    leftOffset L_I p = ∑ q : Fin m, if q.castSucc < p then L_I q else 0 := by rfl
@[simp, grind =] theorem leftOffset_zero (L_I : Fin m → ℕ) : leftOffset L_I 0 = 0 := by
  simp [leftOffset_def]
@[simp, grind =] theorem leftOffset_succ (L_I : Fin m → ℕ) (q : Fin m) :
    leftOffset L_I q.succ = leftOffset L_I q.castSucc + L_I q := by
  rw [leftOffset_def, leftOffset_def]
  have hsplit : ∀ a : Fin m, (if a.castSucc < q.succ then L_I a else 0) =
      (if a.castSucc < q.castSucc then L_I a else 0) + (if a = q then L_I a else 0) := fun a ↦ by
    by_cases haq : a = q
    · subst haq; simp
    · have hiff : a.castSucc < q.succ ↔ a.castSucc < q.castSucc := by
        simp only [← Fin.val_fin_lt, Fin.val_castSucc, Fin.val_succ]
        have := fun h ↦ haq (Fin.ext h); omega
      simp [haq, hiff]
  simp_rw [hsplit]; rw [Finset.sum_add_distrib, sum_ite_eq_of_fin]
@[simp, grind =] theorem leftOffset_last (L_I : Fin m → ℕ) :
    leftOffset L_I (Fin.last m) = ∑ q : Fin m, L_I q :=
  Finset.sum_congr rfl fun q _ ↦ by simp [Fin.castSucc_lt_last q]
theorem leftOffset_mono (L_I : Fin m → ℕ) : Monotone (leftOffset L_I) := fun _ _ hp ↦ by
  refine Finset.sum_le_sum fun q _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h1 hp) h2
  · exact Nat.zero_le _
  · exact le_rfl
theorem leftOffset_le_sum (L_I : Fin m → ℕ) (p : Fin (m + 1)) :
    leftOffset L_I p ≤ ∑ q : Fin m, L_I q := by
  simpa [leftOffset_last] using leftOffset_mono L_I (Fin.le_last p)

/-- Cumulative right-site offset $\sum_{q < p} L_q^{\mathrm{II}}$ excluded at layer $p$. -/
def rightOffset (L_II : Fin m → ℕ) (p : Fin (m + 1)) : ℕ :=
  ∑ q : Fin m, if q.castSucc < p then L_II q else 0
theorem rightOffset_def (L_II : Fin m → ℕ) (p : Fin (m + 1)) :
    rightOffset L_II p = ∑ q : Fin m, if q.castSucc < p then L_II q else 0 := by rfl
@[simp, grind =] theorem rightOffset_zero (L_II : Fin m → ℕ) : rightOffset L_II 0 = 0 := by
  exact leftOffset_zero L_II
@[simp, grind =] theorem rightOffset_succ (L_II : Fin m → ℕ) (q : Fin m) :
    rightOffset L_II q.succ = rightOffset L_II q.castSucc + L_II q := by
  exact leftOffset_succ L_II q
@[simp, grind =] theorem rightOffset_last (L_II : Fin m → ℕ) :
    rightOffset L_II (Fin.last m) = ∑ q : Fin m, L_II q := by exact leftOffset_last L_II
theorem rightOffset_mono (L_II : Fin m → ℕ) : Monotone (rightOffset L_II) := by
  exact leftOffset_mono L_II
theorem rightOffset_le_sum (L_II : Fin m → ℕ) (p : Fin (m + 1)) :
    rightOffset L_II p ≤ ∑ q : Fin m, L_II q := by exact leftOffset_le_sum L_II p

/-- Rightmost top-layer coordinate $L^{\mathrm{I}} := \sum_{q=1}^{M-1} L_q^{\mathrm{I}} + L_M$. -/
def topRightCoord (L_I : Fin m → ℕ) (L_top : ℕ) : ℕ := (∑ q : Fin m, L_I q) + L_top
theorem topRightCoord_def (L_I : Fin m → ℕ) (L_top : ℕ) :
    topRightCoord L_I L_top = (∑ q : Fin m, L_I q) + L_top := by rfl
/-- Total count $\sum_q L_q^{\mathrm{I}} + L_M + \sum_q L_q^{\mathrm{II}}$ of quantum sites. -/
def totalCoords (L_I L_II : Fin m → ℕ) (L_top : ℕ) : ℕ :=
  (∑ q : Fin m, L_I q) + L_top + ∑ q : Fin m, L_II q
theorem totalCoords_def (L_I L_II : Fin m → ℕ) (L_top : ℕ) :
    totalCoords L_I L_II L_top = (∑ q : Fin m, L_I q) + L_top + ∑ q : Fin m, L_II q := by rfl
/-- Coordinate interval $\widehat{\boldsymbol{I}}_{k_p}^{(p)}$ spanning layers $p, \dots, M$. -/
def hatI (L_I L_II : Fin m → ℕ) (L_top : ℕ) (p : Fin (m + 1)) : Finset ℕ :=
  Finset.Icc (leftOffset L_I p + 1) (totalCoords L_I L_II L_top - rightOffset L_II p)
theorem hatI_def (L_I L_II : Fin m → ℕ) (L_top : ℕ) (p : Fin (m + 1)) : hatI L_I L_II L_top p =
    Finset.Icc (leftOffset L_I p + 1) (totalCoords L_I L_II L_top - rightOffset L_II p) := by rfl
/-- Unique layer `p : Fin (m + 1)` containing global coordinate `r ∈ 1 .. totalCoords`. -/
def coordLayer (L_I L_II : Fin m → ℕ) (L_top : ℕ) (r : ℕ) : Fin (m + 1) :=
  ⟨(Finset.univ.filter fun q : Fin m ↦ r ∈ hatI L_I L_II L_top q.succ).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m))⟩
theorem coordLayer_def (L_I L_II : Fin m → ℕ) (L_top : ℕ) (r : ℕ) :
    (coordLayer L_I L_II L_top r).1 =
      (Finset.univ.filter fun q : Fin m ↦ r ∈ hatI L_I L_II L_top q.succ).card := by rfl
/-- Global 1-indexed coordinate of left quantum site `(q, idx)` in layer `q`. -/
def leftSiteCoord (L_I : Fin m → ℕ) (q : Fin m) (idx : Fin (L_I q)) : ℕ :=
  leftOffset L_I q.castSucc + idx.1 + 1
theorem leftSiteCoord_def (L_I : Fin m → ℕ) (q : Fin m) (idx : Fin (L_I q)) :
    leftSiteCoord L_I q idx = leftOffset L_I q.castSucc + idx.1 + 1 := by rfl
/-- Global 1-indexed coordinate of top quantum site `idx` in layer `M`. -/
def topSiteCoord (L_I : Fin m → ℕ) {L_top : ℕ} (idx : Fin L_top) : ℕ :=
  leftOffset L_I (Fin.last m) + idx.1 + 1
theorem topSiteCoord_def (L_I : Fin m → ℕ) {L_top : ℕ} (idx : Fin L_top) :
    topSiteCoord L_I idx = leftOffset L_I (Fin.last m) + idx.1 + 1 := by rfl
/-- Global 1-indexed coordinate of right quantum site `(q, idx)` in layer `q`, ordered
$\boldsymbol{y}_{\mathrm{II}}^{(M-1)}, \dots, \boldsymbol{y}_{\mathrm{II}}^{(1)}$ left to right. -/
def rightSiteCoord (L_I L_II : Fin m → ℕ) (L_top : ℕ) (q : Fin m) (idx : Fin (L_II q)) : ℕ :=
  (∑ a : Fin m, L_I a) + L_top + (∑ a : Fin m, if q < a then L_II a else 0) + idx.1 + 1
theorem rightSiteCoord_def (L_I L_II : Fin m → ℕ) (L_top : ℕ) (q : Fin m) (idx : Fin (L_II q)) :
    rightSiteCoord L_I L_II L_top q idx =
      (∑ a : Fin m, L_I a) + L_top + (∑ a : Fin m, if q < a then L_II a else 0) + idx.1 + 1 := by
  rfl

section CoordAPI
variable (L_I L_II : Fin m → ℕ) (L_top : ℕ)
theorem totalCoords_sub_rightOffset_eq (p : Fin (m + 1)) :
    totalCoords L_I L_II L_top - rightOffset L_II p =
      topRightCoord L_I L_top + ∑ q : Fin m, if p ≤ q.castSucc then L_II q else 0 := by
  have hsum : (∑ q : Fin m, L_II q) =
      rightOffset L_II p + ∑ q : Fin m, if p ≤ q.castSucc then L_II q else 0 := by
    rw [rightOffset_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by
      by_cases h : q.castSucc < p <;> simp [h, not_le_of_gt, le_of_not_gt]
  rw [totalCoords_def, topRightCoord_def, hsum]; omega
theorem leftOffset_le_totalCoords_sub_rightOffset (p : Fin (m + 1)) :
    leftOffset L_I p ≤ totalCoords L_I L_II L_top - rightOffset L_II p := by
  rw [totalCoords_sub_rightOffset_eq, topRightCoord_def]; have := leftOffset_le_sum L_I p; omega
@[simp, grind =] theorem mem_hatI_iff {L_I L_II : Fin m → ℕ} {L_top : ℕ} {p : Fin (m + 1)}
    {r : ℕ} : r ∈ hatI L_I L_II L_top p ↔
      leftOffset L_I p + 1 ≤ r ∧ r ≤ totalCoords L_I L_II L_top - rightOffset L_II p := by
  rw [hatI_def, Finset.mem_Icc]
@[simp, grind =] theorem hatI_zero : hatI L_I L_II L_top 0 =
    Finset.Icc 1 (totalCoords L_I L_II L_top) := by simp [hatI_def]
@[simp, grind =] theorem hatI_last : hatI L_I L_II L_top (Fin.last m) =
    Finset.Icc (leftOffset L_I (Fin.last m) + 1) (topRightCoord L_I L_top) := by
  rw [hatI_def, totalCoords_sub_rightOffset_eq]
  have hsum : (∑ q : Fin m, if Fin.last m ≤ q.castSucc then L_II q else 0) = 0 :=
    Finset.sum_eq_zero fun q _ ↦ by simp [not_le_of_gt (Fin.castSucc_lt_last q)]
  rw [hsum, add_zero]
theorem hatI_anti : Antitone (hatI L_I L_II L_top) := fun _ _ hp _ hr ↦ by
  rw [mem_hatI_iff] at hr ⊢
  have := leftOffset_mono L_I hp; have := rightOffset_mono L_II hp; omega

@[simp, grind =] theorem card_hatI (p : Fin (m + 1)) :
    (hatI L_I L_II L_top p).card = (∑ q : Fin m, if p ≤ q.castSucc then L_I q else 0) + L_top +
      ∑ q : Fin m, if p ≤ q.castSucc then L_II q else 0 := by
  rw [hatI_def, Nat.card_Icc]
  have hsum : (∑ q : Fin m, L_I q) =
      leftOffset L_I p + ∑ q : Fin m, if p ≤ q.castSucc then L_I q else 0 := by
    rw [leftOffset_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by
      by_cases h : q.castSucc < p <;> simp [h, not_le_of_gt, le_of_not_gt]
  rw [totalCoords_sub_rightOffset_eq, topRightCoord_def, hsum]; omega
@[grind =] theorem card_hatI_last : (hatI L_I L_II L_top (Fin.last m)).card = L_top := by
  rw [hatI_last, Nat.card_Icc, leftOffset_last, topRightCoord_def]; omega
@[simp, grind =] theorem card_hatI_sdiff_succ (q : Fin m) :
    (hatI L_I L_II L_top q.castSucc \ hatI L_I L_II L_top q.succ).card = L_I q + L_II q := by
  rw [Finset.card_sdiff_of_subset (hatI_anti L_I L_II L_top (Fin.castSucc_le_succ q)),
    card_hatI, card_hatI, sum_castSucc_le_split L_I q, sum_castSucc_le_split L_II q]; omega

theorem mem_hatI_succ_iff_le_coordLayer {L_I L_II : Fin m → ℕ} {L_top r : ℕ} {q : Fin m} :
    r ∈ hatI L_I L_II L_top q.succ ↔ q.succ ≤ coordLayer L_I L_II L_top r := by
  let S := Finset.univ.filter fun a : Fin m ↦ r ∈ hatI L_I L_II L_top a.succ
  have hS := fin_downward_closed_eq_filter (S := S) fun a b hab hb ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact hatI_anti L_I L_II L_top (Fin.succ_le_succ_iff.mpr hab) hb
  have hmem : q ∈ S ↔ q.1 < S.card := by conv_lhs => rw [hS]; simp
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  rw [hmem, ← Fin.val_fin_le, Fin.val_succ, coordLayer_def]; omega
theorem mem_hatI_iff_le_coordLayer {L_I L_II : Fin m → ℕ} {L_top r : ℕ}
    (hr : r ∈ Finset.Icc 1 (totalCoords L_I L_II L_top)) (p : Fin (m + 1)) :
    r ∈ hatI L_I L_II L_top p ↔ p ≤ coordLayer L_I L_II L_top r := by
  refine Fin.cases ?_ (fun q ↦ mem_hatI_succ_iff_le_coordLayer) p; simp [hr]

theorem coordLayer_eq_iff {L_I L_II : Fin m → ℕ} {L_top r : ℕ}
    (hr : r ∈ Finset.Icc 1 (totalCoords L_I L_II L_top)) (p : Fin (m + 1)) :
    coordLayer L_I L_II L_top r = p ↔
      r ∈ hatI L_I L_II L_top p ∧ ∀ q : Fin m, p = q.castSucc → r ∉ hatI L_I L_II L_top q.succ := by
  rw [mem_hatI_iff_le_coordLayer hr]
  refine ⟨fun h ↦ h ▸ ⟨le_rfl, fun q hq hm ↦ not_lt_of_ge
    (hq ▸ mem_hatI_succ_iff_le_coordLayer.mp hm) Fin.castSucc_lt_succ⟩, fun ⟨hle, hnot⟩ ↦ ?_⟩
  rcases lt_or_eq_of_le hle with hlt | rfl
  · obtain ⟨q, rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt (lt_of_lt_of_le hlt (Fin.le_last _)))
    have hv : q.1 < (coordLayer L_I L_II L_top r).1 := hlt
    exact absurd (mem_hatI_succ_iff_le_coordLayer.mpr
      (Fin.le_iff_val_le_val.mpr (by simp; omega))) (hnot q rfl)
  · rfl

theorem rightSiteCoord_eq_sub_rightOffset (q : Fin m) (idx : Fin (L_II q)) :
    rightSiteCoord L_I L_II L_top q idx =
      totalCoords L_I L_II L_top - rightOffset L_II q.succ + idx.1 + 1 := by
  rw [rightSiteCoord_def, totalCoords_sub_rightOffset_eq, topRightCoord_def]
  have hsum : (∑ a : Fin m, if q.succ ≤ a.castSucc then L_II a else 0) =
      ∑ a : Fin m, if q < a then L_II a else 0 := Finset.sum_congr rfl fun a _ ↦ by
    have hiff : q.succ ≤ a.castSucc ↔ q < a := by
      simp only [← Fin.val_fin_le, ← Fin.val_fin_lt, Fin.val_castSucc, Fin.val_succ]; omega
    simp [hiff]
  rw [hsum]
theorem leftSiteCoord_mem_Icc (q : Fin m) (idx : Fin (L_I q)) :
    leftSiteCoord L_I q idx ∈ Finset.Icc 1 (totalCoords L_I L_II L_top) := by
  rw [Finset.mem_Icc, leftSiteCoord_def, totalCoords_def]
  have hle := leftOffset_le_sum L_I q.succ; rw [leftOffset_succ] at hle; omega
theorem topSiteCoord_mem_Icc {L_top : ℕ} (idx : Fin L_top) :
    topSiteCoord L_I idx ∈ Finset.Icc 1 (totalCoords L_I L_II L_top) := by
  rw [Finset.mem_Icc, topSiteCoord_def, leftOffset_last, totalCoords_def]; omega
theorem rightSiteCoord_mem_Icc (q : Fin m) (idx : Fin (L_II q)) :
    rightSiteCoord L_I L_II L_top q idx ∈ Finset.Icc 1 (totalCoords L_I L_II L_top) := by
  rw [Finset.mem_Icc, rightSiteCoord_eq_sub_rightOffset]
  have := rightOffset_le_sum L_II q.succ; have := rightOffset_succ L_II q
  have : rightOffset L_II q.succ ≤ totalCoords L_I L_II L_top := by rw [totalCoords_def]; omega
  omega

@[simp, grind =] theorem coordLayer_leftSiteCoord (q : Fin m) (idx : Fin (L_I q)) :
    coordLayer L_I L_II L_top (leftSiteCoord L_I q idx) = q.castSucc := by
  rw [coordLayer_eq_iff (leftSiteCoord_mem_Icc L_I L_II L_top q idx)]
  refine ⟨?_, fun q' hq' ↦ ?_⟩
  · rw [mem_hatI_iff, leftSiteCoord_def]
    have hle := leftOffset_le_totalCoords_sub_rightOffset L_I L_II L_top q.succ
    rw [leftOffset_succ] at hle; have := rightOffset_mono L_II (Fin.castSucc_le_succ q); omega
  · cases Fin.castSucc_injective m hq'; rw [mem_hatI_iff, leftSiteCoord_def, leftOffset_succ]; omega
@[simp, grind =] theorem coordLayer_topSiteCoord {L_top : ℕ} (idx : Fin L_top) :
    coordLayer L_I L_II L_top (topSiteCoord L_I idx) = Fin.last m := by
  rw [coordLayer_eq_iff (topSiteCoord_mem_Icc L_I L_II idx)]
  refine ⟨?_, fun q hq ↦ absurd hq.symm (Fin.castSucc_lt_last q).ne⟩
  rw [hatI_last, Finset.mem_Icc, topSiteCoord_def, leftOffset_last, topRightCoord_def]; omega
@[simp, grind =] theorem coordLayer_rightSiteCoord (q : Fin m) (idx : Fin (L_II q)) :
    coordLayer L_I L_II L_top (rightSiteCoord L_I L_II L_top q idx) = q.castSucc := by
  rw [coordLayer_eq_iff (rightSiteCoord_mem_Icc L_I L_II L_top q idx)]
  refine ⟨?_, fun q' hq' ↦ ?_⟩
  · rw [mem_hatI_iff, rightSiteCoord_eq_sub_rightOffset]
    have := leftOffset_le_totalCoords_sub_rightOffset L_I L_II L_top q.succ
    have := rightOffset_succ L_II q; have := leftOffset_mono L_I (Fin.castSucc_le_succ q)
    have : rightOffset L_II q.succ ≤ totalCoords L_I L_II L_top := by
      rw [totalCoords_def]; exact (rightOffset_le_sum L_II q.succ).trans (by omega)
    omega
  · cases Fin.castSucc_injective m hq'
    rw [mem_hatI_iff, rightSiteCoord_eq_sub_rightOffset]; omega

end CoordAPI

private def lowerOfCoord {L_I L_II : Fin m → ℕ} {L_top r : ℕ}
    (hp : coordLayer L_I L_II L_top r ≠ Fin.last m) : Fin m :=
  ⟨(coordLayer L_I L_II L_top r).1, by
    have := (coordLayer L_I L_II L_top r).is_le
    have : (coordLayer L_I L_II L_top r).1 ≠ m := fun h ↦ hp (Fin.ext h); omega⟩
private theorem lowerOfCoord_castSucc {L_I L_II : Fin m → ℕ} {L_top r : ℕ}
    (hp : coordLayer L_I L_II L_top r ≠ Fin.last m) :
    (lowerOfCoord hp).castSucc = coordLayer L_I L_II L_top r := by ext; rfl

/-- Global 1-indexed naive coloring assembled from layerwise left, right, and top color arrays. -/
def globalColor {L_I L_II : Fin m → ℕ} {L_top : ℕ}
    (col_I : (q : Fin m) → Fin (L_I q) → Fin (m + 2))
    (col_II : (q : Fin m) → Fin (L_II q) → Fin (m + 2))
    (col_top : Fin L_top → Fin (m + 2)) (r : ℕ) : Fin (m + 2) :=
  if hr : r ∈ Finset.Icc 1 (totalCoords L_I L_II L_top) then
    if hp : coordLayer L_I L_II L_top r = Fin.last m then
      col_top ⟨r - (leftOffset L_I (Fin.last m) + 1), by
        have hm := (mem_hatI_iff_le_coordLayer hr (Fin.last m)).mpr (by rw [hp])
        rw [hatI_last, Finset.mem_Icc, leftOffset_last, topRightCoord_def] at hm
        rw [leftOffset_last]; omega⟩
    else if hleft : r ≤ leftOffset L_I (lowerOfCoord hp).succ then
      col_I (lowerOfCoord hp) ⟨r - (leftOffset L_I (lowerOfCoord hp).castSucc + 1), by
        have hm := (mem_hatI_iff_le_coordLayer hr _).mpr (lowerOfCoord_castSucc hp).le
        rw [mem_hatI_iff] at hm; have := leftOffset_succ L_I (lowerOfCoord hp); omega⟩
    else
      col_II (lowerOfCoord hp)
        ⟨r - (totalCoords L_I L_II L_top - rightOffset L_II (lowerOfCoord hp).succ + 1), by
          have hm := (mem_hatI_iff_le_coordLayer hr _).mpr (lowerOfCoord_castSucc hp).le
          have hnm : r ∉ hatI L_I L_II L_top (lowerOfCoord hp).succ := by
            rw [mem_hatI_succ_iff_le_coordLayer, ← lowerOfCoord_castSucc hp]
            exact not_le_of_gt Fin.castSucc_lt_succ
          rw [mem_hatI_iff] at hm hnm
          have : rightOffset L_II (lowerOfCoord hp).succ ≤ totalCoords L_I L_II L_top := by
            rw [totalCoords_def]; exact (rightOffset_le_sum L_II _).trans (by omega)
          have := rightOffset_succ L_II (lowerOfCoord hp); omega⟩
  else 0

section GlobalColorAPI
variable {L_I L_II : Fin m → ℕ} {L_top : ℕ}
  (col_I : (q : Fin m) → Fin (L_I q) → Fin (m + 2))
  (col_II : (q : Fin m) → Fin (L_II q) → Fin (m + 2))
  (col_top : Fin L_top → Fin (m + 2))

@[simp, grind =] theorem globalColor_leftSiteCoord (q : Fin m) (idx : Fin (L_I q)) :
    globalColor col_I col_II col_top (leftSiteCoord L_I q idx) = col_I q idx := by
  have hr := leftSiteCoord_mem_Icc L_I L_II L_top q idx
  have hp : coordLayer L_I L_II L_top (leftSiteCoord L_I q idx) ≠ Fin.last m := by
    rw [coordLayer_leftSiteCoord]; exact (Fin.castSucc_lt_last q).ne
  have hq : ∀ hp', lowerOfCoord hp' = q := fun hp' ↦ Fin.castSucc_injective m
    ((lowerOfCoord_castSucc hp').trans (coordLayer_leftSiteCoord L_I L_II L_top q idx))
  have hleft : leftSiteCoord L_I q idx ≤ leftOffset L_I (lowerOfCoord hp).succ := by
    rw [hq hp, leftSiteCoord_def, leftOffset_succ]; omega
  simp only [globalColor, hr, hp, hleft, ↓reduceDIte]
  refine dep_fin_apply_eq col_I (hq _) ?_
  change leftSiteCoord L_I q idx - _ = idx.1; rw [hq _, leftSiteCoord_def]; omega
@[simp, grind =] theorem globalColor_topSiteCoord (idx : Fin L_top) :
    globalColor col_I col_II col_top (topSiteCoord L_I idx) = col_top idx := by
  have hr := topSiteCoord_mem_Icc L_I L_II idx
  have hp := coordLayer_topSiteCoord L_I L_II idx
  simp only [globalColor, hr, hp, ↓reduceDIte]; congr 1; ext; simp [topSiteCoord_def]
@[simp, grind =] theorem globalColor_rightSiteCoord (q : Fin m) (idx : Fin (L_II q)) :
    globalColor col_I col_II col_top (rightSiteCoord L_I L_II L_top q idx) = col_II q idx := by
  have hr := rightSiteCoord_mem_Icc L_I L_II L_top q idx
  have hp : coordLayer L_I L_II L_top (rightSiteCoord L_I L_II L_top q idx) ≠ Fin.last m := by
    rw [coordLayer_rightSiteCoord]; exact (Fin.castSucc_lt_last q).ne
  have hq : ∀ hp', lowerOfCoord hp' = q := fun hp' ↦ Fin.castSucc_injective m
    ((lowerOfCoord_castSucc hp').trans (coordLayer_rightSiteCoord L_I L_II L_top q idx))
  have hright : ¬ rightSiteCoord L_I L_II L_top q idx ≤ leftOffset L_I (lowerOfCoord hp).succ := by
    rw [hq hp, rightSiteCoord_eq_sub_rightOffset]
    have := leftOffset_le_totalCoords_sub_rightOffset L_I L_II L_top q.succ; omega
  simp only [globalColor, hr, hp, hright, ↓reduceDIte]
  refine dep_fin_apply_eq col_II (hq _) ?_
  change rightSiteCoord L_I L_II L_top q idx - _ = idx.1
  rw [hq _, rightSiteCoord_eq_sub_rightOffset]; omega

theorem globalColor_reconstruct (col : ℕ → Fin (m + 2)) {r : ℕ}
    (hr : r ∈ Finset.Icc 1 (totalCoords L_I L_II L_top)) :
    globalColor (fun q idx ↦ col (leftSiteCoord L_I q idx))
      (fun q idx ↦ col (rightSiteCoord L_I L_II L_top q idx))
      (fun idx : Fin L_top ↦ col (topSiteCoord L_I idx)) r = col r := by
  simp only [globalColor, hr, ↓reduceDIte]
  by_cases hp : coordLayer L_I L_II L_top r = Fin.last m
  · simp only [hp, ↓reduceDIte, topSiteCoord_def]
    have hm := (mem_hatI_iff_le_coordLayer hr (Fin.last m)).mpr (by rw [hp])
    rw [hatI_last, Finset.mem_Icc] at hm; exact congrArg col (by omega)
  · simp only [hp, ↓reduceDIte]
    by_cases hleft : r ≤ leftOffset L_I (lowerOfCoord hp).succ
    · simp only [hleft, ↓reduceDIte, leftSiteCoord_def]
      have hm := (mem_hatI_iff_le_coordLayer hr _).mpr (lowerOfCoord_castSucc hp).le
      rw [mem_hatI_iff] at hm; exact congrArg col (by omega)
    · simp only [hleft, ↓reduceDIte, rightSiteCoord_eq_sub_rightOffset]
      have hnm : r ∉ hatI L_I L_II L_top (lowerOfCoord hp).succ := by
        rw [mem_hatI_succ_iff_le_coordLayer, ← lowerOfCoord_castSucc hp]
        exact not_le_of_gt Fin.castSucc_lt_succ
      rw [mem_hatI_iff] at hnm; exact congrArg col (by omega)
end GlobalColorAPI
end Coordinates

/-! ### 2. Naive coloring, Foda--Manabe labels, and induced coordinate sets -/

section FodaManabe

variable {m : ℕ}

/-- Foda--Manabe coordinate set $\boldsymbol{I}^{(p)}$ extracted from a naive coloring `col`. -/
def fodaManabeSet (L_I L_II : Fin m → ℕ) (L_top : ℕ) (col : ℕ → Fin (m + 2))
    (p : Fin (m + 1)) : Finset ℕ := (hatI L_I L_II L_top p).filter fun r ↦ (col r).1 ≤ p.1
theorem fodaManabeSet_def (L_I L_II : Fin m → ℕ) (L_top : ℕ) (col : ℕ → Fin (m + 2))
    (p : Fin (m + 1)) : fodaManabeSet L_I L_II L_top col p =
      (hatI L_I L_II L_top p).filter fun r ↦ (col r).1 ≤ p.1 := by rfl
@[simp, grind =] theorem mem_fodaManabeSet_iff {L_I L_II : Fin m → ℕ} {L_top : ℕ}
    {col : ℕ → Fin (m + 2)} {p : Fin (m + 1)} {r : ℕ} :
    r ∈ fodaManabeSet L_I L_II L_top col p ↔
      r ∈ hatI L_I L_II L_top p ∧ (col r).1 ≤ p.1 := by rw [fodaManabeSet_def, Finset.mem_filter]

/-- Admissibility predicate for a Foda--Manabe label tuple $\boldsymbol{I}$. -/
def IsFodaManabeLabel (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L_top : ℕ)
    (I : Fin (m + 1) → Finset ℕ) : Prop :=
  (∀ p : Fin (m + 1), I p ⊆ hatI L_I L_II L_top p) ∧
    (∀ p : Fin (m + 1), (I p).card = k p) ∧
    (∀ q : Fin m, I q.castSucc ∩ hatI L_I L_II L_top q.succ ⊆ I q.succ)

/-- Naive color $i_r^{(a)} \in \{1, \dots, M + 1\}$ reconstructed at global coordinate `r` from
`I`. -/
def colorOfLabel (L_I L_II : Fin m → ℕ) (L_top : ℕ) (I : Fin (m + 1) → Finset ℕ)
    (r : ℕ) : Fin (m + 2) :=
  ⟨(Finset.univ.filter fun p : Fin (m + 1) ↦ p ≤ coordLayer L_I L_II L_top r ∧ r ∉ I p).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin (m + 1)))⟩
theorem colorOfLabel_def (L_I L_II : Fin m → ℕ) (L_top : ℕ) (I : Fin (m + 1) → Finset ℕ) (r : ℕ) :
    (colorOfLabel L_I L_II L_top I r).1 = (Finset.univ.filter fun p : Fin (m + 1) ↦
      p ≤ coordLayer L_I L_II L_top r ∧ r ∉ I p).card := by rfl

/-- Active coordinates at lower layer `q : Fin m` (those in $\widehat{\boldsymbol{I}}^{(q)}$
colored by $\{1, \dots, q + 2\}$). -/
def activeCoords (L_I L_II : Fin m → ℕ) (L_top : ℕ) (I : Fin (m + 1) → Finset ℕ)
    (q : Fin m) : Finset ℕ :=
  (hatI L_I L_II L_top q.castSucc \ hatI L_I L_II L_top q.succ) ∪ I q.succ
theorem activeCoords_def (L_I L_II : Fin m → ℕ) (L_top : ℕ) (I : Fin (m + 1) → Finset ℕ)
    (q : Fin m) : activeCoords L_I L_II L_top I q =
      (hatI L_I L_II L_top q.castSucc \ hatI L_I L_II L_top q.succ) ∪ I q.succ := by rfl

/-- 1-indexed order-preserving rank $|\{y \in S \mid y \le x\}|$ of `x` within `S`. -/
def rankInSet (S : Finset ℕ) (x : ℕ) : ℕ := (S.filter (· ≤ x)).card
theorem rankInSet_def (S : Finset ℕ) (x : ℕ) : rankInSet S x = (S.filter (· ≤ x)).card := by rfl
theorem rankInSet_strictMonoOn (S : Finset ℕ) :
    ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → x < y → rankInSet S x < rankInSet S y :=
  fun _ _ y hy hxy ↦ Finset.card_lt_card
    ⟨fun z hz ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
        (Finset.mem_filter.mp hz).2.trans hxy.le⟩,
      fun hsub ↦ by
        have := (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hy, le_rfl⟩))).2; omega⟩
theorem rankInSet_mem_Icc {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) :
    rankInSet S x ∈ Finset.Icc 1 S.card :=
  Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, le_rfl⟩⟩,
    Finset.card_filter_le _ _⟩

/-- Induced coordinate set $\widetilde{\boldsymbol{I}}_{k_q}^{(q)} \subseteq
\{1, \dots, L_q^{\mathrm{I}} + k_{q+1} + L_q^{\mathrm{II}}\}$. -/
def inducedSet (L_I L_II : Fin m → ℕ) (L_top : ℕ) (I : Fin (m + 1) → Finset ℕ)
    (q : Fin m) : Finset ℕ := (I q.castSucc).image (rankInSet (activeCoords L_I L_II L_top I q))
theorem inducedSet_def (L_I L_II : Fin m → ℕ) (L_top : ℕ) (I : Fin (m + 1) → Finset ℕ)
    (q : Fin m) : inducedSet L_I L_II L_top I q =
      (I q.castSucc).image (rankInSet (activeCoords L_I L_II L_top I q)) := by rfl

/-- 0-indexed sorted element accessor for a finite set of natural numbers (`0` out of bounds). -/
def sortedElem (S : Finset ℕ) (a : ℕ) : ℕ :=
  if ha : a < (S.sort (· ≤ ·)).length then (S.sort (· ≤ ·))[a] else 0
theorem sortedElem_eq_orderEmbOfFin {S : Finset ℕ} {n : ℕ} (hS : S.card = n) (a : Fin n) :
    sortedElem S a.1 = S.orderEmbOfFin hS a := by
  have ha : a.1 < S.card := hS ▸ a.2
  simp only [sortedElem, Finset.length_sort, ha, ↓reduceDIte, Finset.orderEmbOfFin_apply]; rfl
theorem sortedElem_image_of_strictMonoOn {S : Finset ℕ} {n : ℕ} (hS : S.card = n) {f : ℕ → ℕ}
    (hf : ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → x < y → f x < f y) (a : Fin n) :
    sortedElem (S.image f) a.1 = f (sortedElem S a.1) := by
  have hinj : Set.InjOn f S := fun x hx y hy hxy ↦ by
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact absurd hxy (hf hx hy hlt).ne
    · rfl
    · exact absurd hxy.symm (hf hy hx hgt).ne
  have hcard : (S.image f).card = n := by rw [Finset.card_image_of_injOn hinj, hS]
  let g : Fin n ↪o ℕ :=
    OrderEmbedding.ofStrictMono (fun i ↦ f (S.orderEmbOfFin hS i)) fun i j hij ↦
      hf (Finset.orderEmbOfFin_mem S hS i) (Finset.orderEmbOfFin_mem S hS j)
        ((S.orderEmbOfFin hS).strictMono hij)
  have hmem : ∀ i : Fin n, g i ∈ S.image f := fun i ↦
    Finset.mem_image.mpr ⟨S.orderEmbOfFin hS i, Finset.orderEmbOfFin_mem S hS i, rfl⟩
  have hemb := congrFun (Finset.orderEmbOfFin_unique hcard hmem g.strictMono) a
  rw [sortedElem_eq_orderEmbOfFin hcard a, sortedElem_eq_orderEmbOfFin hS a, ← hemb]; rfl

/-- Sorted element $I_a^{(p)}$ (`a : Fin (k p)`) of the Foda--Manabe coordinate set `I p`. -/
def elemI {k : Fin (m + 1) → ℕ} (I : Fin (m + 1) → Finset ℕ) (p : Fin (m + 1))
    (a : Fin (k p)) : ℕ := sortedElem (I p) a.1
theorem elemI_def {k : Fin (m + 1) → ℕ} (I : Fin (m + 1) → Finset ℕ) (p : Fin (m + 1))
    (a : Fin (k p)) : elemI I p a = sortedElem (I p) a.1 := by rfl

/-- Sorted element $\widetilde{I}_a^{(q)}$ (`a : Fin (k q.castSucc)`) of `inducedSet`. -/
def elemTildeI {k : Fin (m + 1) → ℕ} (L_I L_II : Fin m → ℕ) (L_top : ℕ)
    (I : Fin (m + 1) → Finset ℕ) (q : Fin m) (a : Fin (k q.castSucc)) : ℕ :=
  sortedElem (inducedSet L_I L_II L_top I q) a.1
theorem elemTildeI_def {k : Fin (m + 1) → ℕ} (L_I L_II : Fin m → ℕ) (L_top : ℕ)
    (I : Fin (m + 1) → Finset ℕ) (q : Fin m) (a : Fin (k q.castSucc)) :
    elemTildeI L_I L_II L_top I q a = sortedElem (inducedSet L_I L_II L_top I q) a.1 := by rfl

section LabelAPI
variable {k : Fin (m + 1) → ℕ} {L_I L_II : Fin m → ℕ} {L_top : ℕ} {I : Fin (m + 1) → Finset ℕ}

@[simp, grind =] theorem isFodaManabeLabel_iff : IsFodaManabeLabel k L_I L_II L_top I ↔
    (∀ p : Fin (m + 1), I p ⊆ hatI L_I L_II L_top p) ∧ (∀ p : Fin (m + 1), (I p).card = k p) ∧
      (∀ q : Fin m, I q.castSucc ∩ hatI L_I L_II L_top q.succ ⊆ I q.succ) := by rfl
theorem IsFodaManabeLabel.subset_hatI (hI : IsFodaManabeLabel k L_I L_II L_top I)
    (p : Fin (m + 1)) : I p ⊆ hatI L_I L_II L_top p := by exact hI.1 p
theorem IsFodaManabeLabel.card_eq (hI : IsFodaManabeLabel k L_I L_II L_top I)
    (p : Fin (m + 1)) : (I p).card = k p := by exact hI.2.1 p
theorem IsFodaManabeLabel.inter_subset (hI : IsFodaManabeLabel k L_I L_II L_top I)
    (q : Fin m) : I q.castSucc ∩ hatI L_I L_II L_top q.succ ⊆ I q.succ := by exact hI.2.2 q

theorem IsFodaManabeLabel.mem_of_le (hI : IsFodaManabeLabel k L_I L_II L_top I)
    {p₁ p₂ : Fin (m + 1)} (hp : p₁ ≤ p₂) {r : ℕ} (hr1 : r ∈ I p₁)
    (hr2 : r ∈ hatI L_I L_II L_top p₂) : r ∈ I p₂ := by
  have hpv : p₁.1 ≤ p₂.1 := hp; have := p₂.2
  obtain ⟨d, hd⟩ : ∃ d : ℕ, p₂.1 = p₁.1 + d := ⟨p₂.1 - p₁.1, by omega⟩
  induction d generalizing p₁ with
  | zero => exact (Fin.ext (by omega) : p₁ = p₂) ▸ hr1
  | succ d ih =>
    let q : Fin m := ⟨p₁.1, by omega⟩
    have hq_le : q.succ ≤ p₂ := Fin.le_iff_val_le_val.mpr (by simp [q]; omega)
    exact ih hq_le (hI.inter_subset q (Finset.mem_inter.mpr
      ⟨hr1, hatI_anti L_I L_II L_top hq_le hr2⟩)) hq_le (by simp [q]; omega)

theorem colorOfLabel_le_coordLayer_succ (L_I L_II : Fin m → ℕ) (L_top : ℕ)
    (I : Fin (m + 1) → Finset ℕ) (r : ℕ) :
    (colorOfLabel L_I L_II L_top I r).1 ≤ (coordLayer L_I L_II L_top r).1 + 1 := by
  rw [colorOfLabel_def]
  let a := coordLayer L_I L_II L_top r; have := a.2
  have hsub : (Finset.univ.filter fun p : Fin (m + 1) ↦ p ≤ a ∧ r ∉ I p) ⊆
      Finset.univ.filter fun p : Fin (m + 1) ↦ p.1 < a.1 + 1 := fun p hp ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← Fin.val_fin_le] at hp ⊢; omega
  exact (Finset.card_le_card hsub).trans_eq (card_filter_val_lt (by omega))

theorem colorOfLabel_le_iff_mem (hI : IsFodaManabeLabel k L_I L_II L_top I) {r : ℕ}
    (hr : r ∈ Finset.Icc 1 (totalCoords L_I L_II L_top)) {p : Fin (m + 1)}
    (hp : p ≤ coordLayer L_I L_II L_top r) :
    (colorOfLabel L_I L_II L_top I r).1 ≤ p.1 ↔ r ∈ I p := by
  let S := Finset.univ.filter fun p' : Fin (m + 1) ↦
    p' ≤ coordLayer L_I L_II L_top r ∧ r ∉ I p'
  have hS := fin_downward_closed_eq_filter (S := S) fun a b hab hb ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact ⟨hab.trans hb.1, fun ha ↦ hb.2 (hI.mem_of_le hab ha
      ((mem_hatI_iff_le_coordLayer hr b).mpr hb.1))⟩
  have hmem : p ∈ S ↔ p.1 < S.card := by conv_lhs => rw [hS]; simp
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hp] at hmem
  rw [colorOfLabel_def]
  exact ⟨fun hle ↦ by_contra fun hni ↦ by have := hmem.mp hni; omega,
    fun hi ↦ by_contra fun hgt ↦ (hmem.mpr (by omega)) hi⟩

/-- Reconstructing `fodaManabeSet` from `colorOfLabel` recovers any admissible label `I`. -/
theorem fodaManabeSet_colorOfLabel (hI : IsFodaManabeLabel k L_I L_II L_top I) :
    fodaManabeSet L_I L_II L_top (colorOfLabel L_I L_II L_top I) = I := by
  ext p r; rw [mem_fodaManabeSet_iff]
  by_cases hr : r ∈ hatI L_I L_II L_top p
  · have hr0 : r ∈ Finset.Icc 1 (totalCoords L_I L_II L_top) := by
      simpa [hatI_zero] using hatI_anti L_I L_II L_top (Fin.zero_le p) hr
    rw [colorOfLabel_le_iff_mem hI hr0 ((mem_hatI_iff_le_coordLayer hr0 p).mp hr)]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hr, h⟩⟩
  · exact ⟨fun h ↦ absurd h.1 hr, fun h ↦ absurd (hI.subset_hatI p h) hr⟩

/-- Reconstructing `colorOfLabel` from `fodaManabeSet` recovers any layer-bounded `col`. -/
theorem colorOfLabel_fodaManabeSet {col : ℕ → Fin (m + 2)}
    (hcol : ∀ r ∈ Finset.Icc 1 (totalCoords L_I L_II L_top),
      (col r).1 ≤ (coordLayer L_I L_II L_top r).1 + 1)
    {r : ℕ} (hr : r ∈ Finset.Icc 1 (totalCoords L_I L_II L_top)) :
    colorOfLabel L_I L_II L_top (fodaManabeSet L_I L_II L_top col) r = col r := by
  ext; rw [colorOfLabel_def]
  have := hcol r hr; have := (coordLayer L_I L_II L_top r).2
  have hfilt : (Finset.univ.filter fun p : Fin (m + 1) ↦
      p ≤ coordLayer L_I L_II L_top r ∧ r ∉ fodaManabeSet L_I L_II L_top col p) =
      Finset.univ.filter fun p : Fin (m + 1) ↦ p.1 < (col r).1 := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_fodaManabeSet_iff]
    exact ⟨fun ⟨hp, hnot⟩ ↦ by
      have hm := (mem_hatI_iff_le_coordLayer hr p).mpr hp
      by_contra hge; exact hnot ⟨hm, by omega⟩,
      fun hlt ↦ ⟨Fin.le_iff_val_le_val.mpr (by omega), fun ⟨_, hle⟩ ↦ by omega⟩⟩
  rw [hfilt, card_filter_val_lt (by omega)]

theorem colorOfLabel_topRightCoord_eq_last_iff (hL : 1 ≤ L_top)
    (hI : IsFodaManabeLabel k L_I L_II L_top I) :
    colorOfLabel L_I L_II L_top I (topRightCoord L_I L_top) = Fin.last (m + 1) ↔
      topRightCoord L_I L_top ∉ I (Fin.last m) := by
  have hmem_last : topRightCoord L_I L_top ∈ hatI L_I L_II L_top (Fin.last m) := by
    rw [hatI_last, Finset.mem_Icc, leftOffset_last, topRightCoord_def]; omega
  have hr0 : topRightCoord L_I L_top ∈ Finset.Icc 1 (totalCoords L_I L_II L_top) := by
    simpa [hatI_zero] using hatI_anti L_I L_II L_top (Fin.zero_le _) hmem_last
  have hiff := colorOfLabel_le_iff_mem hI hr0 ((mem_hatI_iff_le_coordLayer hr0 _).mp hmem_last)
  have := (colorOfLabel L_I L_II L_top I (topRightCoord L_I L_top)).2
  rw [Fin.ext_iff, Fin.val_last]; rw [Fin.val_last] at hiff
  exact ⟨fun heq hmem ↦ by have := hiff.mpr hmem; omega,
    fun hnot ↦ by by_contra hne; exact hnot (hiff.mp (by omega))⟩

theorem activeCoords_eq_filter_colorOfLabel (hI : IsFodaManabeLabel k L_I L_II L_top I)
    (q : Fin m) : activeCoords L_I L_II L_top I q =
      (hatI L_I L_II L_top q.castSucc).filter fun r ↦
        (colorOfLabel L_I L_II L_top I r).1 ≤ q.1 + 1 := by
  ext r; rw [activeCoords_def, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]
  by_cases hr_succ : r ∈ hatI L_I L_II L_top q.succ
  · have hr_cast := hatI_anti L_I L_II L_top (Fin.castSucc_le_succ q) hr_succ
    have hr0 : r ∈ Finset.Icc 1 (totalCoords L_I L_II L_top) := by
      simpa [hatI_zero] using hatI_anti L_I L_II L_top (Fin.zero_le _) hr_cast
    have hiff := colorOfLabel_le_iff_mem hI hr0 (mem_hatI_succ_iff_le_coordLayer.mp hr_succ)
    simp [hr_succ, hr_cast, ← hiff]
  · by_cases hr_cast : r ∈ hatI L_I L_II L_top q.castSucc
    · have hr0 : r ∈ Finset.Icc 1 (totalCoords L_I L_II L_top) := by
        simpa [hatI_zero] using hatI_anti L_I L_II L_top (Fin.zero_le _) hr_cast
      have hlayer : coordLayer L_I L_II L_top r = q.castSucc :=
        (coordLayer_eq_iff hr0 q.castSucc).mpr
          ⟨hr_cast, fun q' hq' ↦ (Fin.castSucc_injective m hq') ▸ hr_succ⟩
      have hub := colorOfLabel_le_coordLayer_succ L_I L_II L_top I r
      rw [hlayer, Fin.val_castSucc] at hub; simp [hr_succ, hr_cast, hub]
    · have hni : r ∉ I q.succ := fun hi ↦
        hr_cast (hatI_anti L_I L_II L_top (Fin.castSucc_le_succ q) (hI.subset_hatI q.succ hi))
      simp [hr_succ, hr_cast, hni]

theorem subset_activeCoords (hI : IsFodaManabeLabel k L_I L_II L_top I) (q : Fin m) :
    I q.castSucc ⊆ activeCoords L_I L_II L_top I q := fun r hr ↦ by
  rw [activeCoords_def, Finset.mem_union, Finset.mem_sdiff]
  by_cases hs : r ∈ hatI L_I L_II L_top q.succ
  · exact Or.inr (hI.inter_subset q (Finset.mem_inter.mpr ⟨hr, hs⟩))
  · exact Or.inl ⟨hI.subset_hatI q.castSucc hr, hs⟩
theorem card_activeCoords (hI : IsFodaManabeLabel k L_I L_II L_top I) (q : Fin m) :
    (activeCoords L_I L_II L_top I q).card = L_I q + k q.succ + L_II q := by
  rw [activeCoords_def, Finset.card_union_of_disjoint, card_hatI_sdiff_succ, hI.card_eq q.succ]
  · omega
  · exact Finset.disjoint_left.mpr fun r hr1 hr2 ↦
      (Finset.mem_sdiff.mp hr1).2 (hI.subset_hatI q.succ hr2)
theorem inducedSet_subset_Icc (hI : IsFodaManabeLabel k L_I L_II L_top I) (q : Fin m) :
    inducedSet L_I L_II L_top I q ⊆ Finset.Icc 1 (L_I q + k q.succ + L_II q) := by
  intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
  rw [← card_activeCoords hI q]; exact rankInSet_mem_Icc (subset_activeCoords hI q hx)
theorem card_inducedSet (hI : IsFodaManabeLabel k L_I L_II L_top I) (q : Fin m) :
    (inducedSet L_I L_II L_top I q).card = k q.castSucc := by
  rw [inducedSet_def, Finset.card_image_of_injOn, hI.card_eq q.castSucc]
  intro x hx y hy hxy
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact absurd hxy (rankInSet_strictMonoOn _ (subset_activeCoords hI q hx)
      (subset_activeCoords hI q hy) hlt).ne
  · rfl
  · exact absurd hxy.symm (rankInSet_strictMonoOn _ (subset_activeCoords hI q hy)
      (subset_activeCoords hI q hx) hgt).ne

theorem elemI_eq_orderEmbOfFin (hI : IsFodaManabeLabel k L_I L_II L_top I)
    (p : Fin (m + 1)) (a : Fin (k p)) : elemI I p a = (I p).orderEmbOfFin (hI.card_eq p) a := by
  exact sortedElem_eq_orderEmbOfFin (hI.card_eq p) a
theorem elemI_mem (hI : IsFodaManabeLabel k L_I L_II L_top I) (p : Fin (m + 1))
    (a : Fin (k p)) : elemI I p a ∈ I p := by
  rw [elemI_eq_orderEmbOfFin hI]; exact Finset.orderEmbOfFin_mem _ _ a
theorem elemI_strictMono (hI : IsFodaManabeLabel k L_I L_II L_top I)
    (p : Fin (m + 1)) : StrictMono (elemI (k := k) I p) := fun a b hab ↦ by
  rw [elemI_eq_orderEmbOfFin hI, elemI_eq_orderEmbOfFin hI]
  exact ((I p).orderEmbOfFin (hI.card_eq p)).strictMono hab
theorem image_elemI (hI : IsFodaManabeLabel k L_I L_II L_top I) (p : Fin (m + 1)) :
    Finset.univ.image (elemI (k := k) I p) = I p := by
  ext x; rw [Finset.mem_image]
  refine ⟨fun ⟨a, _, ha⟩ ↦ ha ▸ elemI_mem hI p a, fun hx ↦ ?_⟩
  have hxr : x ∈ Set.range ((I p).orderEmbOfFin (hI.card_eq p)) := by
    rw [Finset.range_orderEmbOfFin]; exact hx
  rcases hxr with ⟨a, ha⟩
  exact ⟨a, Finset.mem_univ a, by rw [elemI_eq_orderEmbOfFin hI, ha]⟩

theorem elemTildeI_eq_rankInSet (hI : IsFodaManabeLabel k L_I L_II L_top I)
    (q : Fin m) (a : Fin (k q.castSucc)) : elemTildeI L_I L_II L_top I q a =
      rankInSet (activeCoords L_I L_II L_top I q) (elemI I q.castSucc a) := by
  rw [elemTildeI_def, inducedSet_def, elemI_def]
  exact sortedElem_image_of_strictMonoOn (hI.card_eq q.castSucc)
    (fun x hx y hy hlt ↦ rankInSet_strictMonoOn _
      (subset_activeCoords hI q hx) (subset_activeCoords hI q hy) hlt) a
theorem elemTildeI_mem_Icc (hI : IsFodaManabeLabel k L_I L_II L_top I)
    (q : Fin m) (a : Fin (k q.castSucc)) :
    elemTildeI L_I L_II L_top I q a ∈ Finset.Icc 1 (L_I q + k q.succ + L_II q) := by
  rw [elemTildeI_eq_rankInSet hI, ← card_activeCoords hI q]
  exact rankInSet_mem_Icc (subset_activeCoords hI q (elemI_mem hI q.castSucc a))
theorem elemTildeI_strictMono (hI : IsFodaManabeLabel k L_I L_II L_top I)
    (q : Fin m) : StrictMono (elemTildeI (k := k) L_I L_II L_top I q) := fun a b hab ↦ by
  rw [elemTildeI_eq_rankInSet hI, elemTildeI_eq_rankInSet hI]
  exact rankInSet_strictMonoOn _ (subset_activeCoords hI q (elemI_mem hI q.castSucc a))
    (subset_activeCoords hI q (elemI_mem hI q.castSucc b)) (elemI_strictMono hI q.castSucc hab)
end LabelAPI
end FodaManabe

/-! ### 3. Merged spectral sequences, dynamical counting symbols, and shifted parameters -/

section MergedAndDynamical
section MergedVars
variable {K : Type*} {L₁ K₂ L₂ : ℕ} (vI : Fin L₁ → K) (u : Fin K₂ → K) (vII : Fin L₂ → K)

/-- 0-indexed merged spectral sequence $(v_{\mathrm{I}}, u, v_{\mathrm{II}})$. -/
def mergedVarFin (idx : Fin (L₁ + K₂ + L₂)) : K :=
  if h1 : idx.1 < L₁ then vI ⟨idx.1, h1⟩
  else if h2 : idx.1 < L₁ + K₂ then u ⟨idx.1 - L₁, by omega⟩
  else vII ⟨idx.1 - (L₁ + K₂), by omega⟩
theorem mergedVarFin_def (idx : Fin (L₁ + K₂ + L₂)) : mergedVarFin vI u vII idx =
    if h1 : idx.1 < L₁ then vI ⟨idx.1, h1⟩
    else if h2 : idx.1 < L₁ + K₂ then u ⟨idx.1 - L₁, by omega⟩
    else vII ⟨idx.1 - (L₁ + K₂), by omega⟩ := by rfl
@[simp, grind =] theorem mergedVarFin_left (j : Fin L₁) :
    mergedVarFin vI u vII ⟨j.1, by omega⟩ = vI j := by simp [mergedVarFin_def, j.2]
@[simp, grind =] theorem mergedVarFin_mid (j : Fin K₂) :
    mergedVarFin vI u vII ⟨L₁ + j.1, by omega⟩ = u j := by
  have h1 : ¬ L₁ + j.1 < L₁ := by omega
  have h2 : L₁ + j.1 < L₁ + K₂ := by omega
  simp [mergedVarFin_def, h1, h2]
@[simp, grind =] theorem mergedVarFin_right (j : Fin L₂) :
    mergedVarFin vI u vII ⟨L₁ + K₂ + j.1, by omega⟩ = vII j := by
  have h1 : ¬ L₁ + K₂ + j.1 < L₁ := by omega
  have h2 : ¬ L₁ + K₂ + j.1 < L₁ + K₂ := by omega
  simp [mergedVarFin_def, h1, h2]

variable [Zero K]

/-- 1-indexed merged spectral sequence $m_i^{L_1, K_2, L_2}(v_{\mathrm{I}} \mid u \mid
v_{\mathrm{II}})$ (`0` outside `1 .. L₁ + K₂ + L₂`). -/
def mergedVar (i : ℕ) : K :=
  if hi : 1 ≤ i ∧ i ≤ L₁ + K₂ + L₂ then mergedVarFin vI u vII ⟨i - 1, by omega⟩ else 0
theorem mergedVar_def (i : ℕ) : mergedVar vI u vII i =
    if hi : 1 ≤ i ∧ i ≤ L₁ + K₂ + L₂ then mergedVarFin vI u vII ⟨i - 1, by omega⟩ else 0 := by rfl
@[simp, grind =] theorem mergedVar_succ_eq_mergedVarFin (idx : Fin (L₁ + K₂ + L₂)) :
    mergedVar vI u vII (idx.1 + 1) = mergedVarFin vI u vII idx := by
  have hi : 1 ≤ idx.1 + 1 ∧ idx.1 + 1 ≤ L₁ + K₂ + L₂ := ⟨by omega, by omega⟩
  simp [mergedVar_def, hi]
@[simp, grind =] theorem mergedVar_left (j : Fin L₁) : mergedVar vI u vII (j.1 + 1) = vI j := by
  simpa using mergedVar_succ_eq_mergedVarFin vI u vII ⟨j.1, by omega⟩
@[simp, grind =] theorem mergedVar_mid (j : Fin K₂) :
    mergedVar vI u vII (L₁ + j.1 + 1) = u j := by
  simpa using mergedVar_succ_eq_mergedVarFin vI u vII ⟨L₁ + j.1, by omega⟩
@[simp, grind =] theorem mergedVar_right (j : Fin L₂) :
    mergedVar vI u vII (L₁ + K₂ + j.1 + 1) = vII j := by
  have h := mergedVar_succ_eq_mergedVarFin vI u vII ⟨L₁ + K₂ + j.1, by omega⟩
  rwa [mergedVarFin_right] at h
end MergedVars

/-- Dynamical counting symbol $C^{(p)}(r, l)$: sites in $\widehat{\boldsymbol{I}}^{(p)}$ with
index $\le r$ colored by $l$. -/
def colorCount {m : ℕ} (L_I L_II : Fin m → ℕ) (L_top : ℕ) (col : ℕ → Fin (m + 2))
    (p : Fin (m + 1)) (r : ℕ) (l : Fin (m + 2)) : ℕ :=
  ((hatI L_I L_II L_top p).filter fun j ↦ j ≤ r ∧ col j = l).card
theorem colorCount_def {m : ℕ} (L_I L_II : Fin m → ℕ) (L_top : ℕ) (col : ℕ → Fin (m + 2))
    (p : Fin (m + 1)) (r : ℕ) (l : Fin (m + 2)) : colorCount L_I L_II L_top col p r l =
      ((hatI L_I L_II L_top p).filter fun j ↦ j ≤ r ∧ col j = l).card := by rfl

section ShiftedLam
variable {m : ℕ} {K : Type*} [AddCommGroup K] (γ : K) (L_I : Fin m → ℕ)

/-- Shifted dynamical parameter $\lambda^{[p]} = \lambda + \gamma \sum_{q \ge p} \sum_{j}
\mu_{i_{q, j}^{\mathrm{I}}}$ at the northwest corner of layer $p$. -/
def shiftedLambda (col_I : (q : Fin m) → Fin (L_I q) → Fin (m + 2)) (lam : Fin (m + 2) → K)
    (p : Fin (m + 1)) : Fin (m + 2) → K :=
  lam + ∑ q : Fin m,
    if p ≤ q.castSucc then ∑ j : Fin (L_I q), (Pi.single (col_I q j) γ : Fin (m + 2) → K) else 0
theorem shiftedLambda_def (col_I : (q : Fin m) → Fin (L_I q) → Fin (m + 2))
    (lam : Fin (m + 2) → K) (p : Fin (m + 1)) :
    shiftedLambda γ L_I col_I lam p = lam + ∑ q : Fin m, if p ≤ q.castSucc then
      ∑ j : Fin (L_I q), (Pi.single (col_I q j) γ : Fin (m + 2) → K) else 0 := by rfl
@[simp, grind =] theorem shiftedLambda_last (col_I : (q : Fin m) → Fin (L_I q) → Fin (m + 2))
    (lam : Fin (m + 2) → K) : shiftedLambda γ L_I col_I lam (Fin.last m) = lam := by
  rw [shiftedLambda_def]
  have hsum : (∑ q : Fin m, if Fin.last m ≤ q.castSucc then
      ∑ j : Fin (L_I q), (Pi.single (col_I q j) γ : Fin (m + 2) → K) else 0) = 0 :=
    Finset.sum_eq_zero fun q _ ↦ by simp [not_le_of_gt (Fin.castSucc_lt_last q)]
  rw [hsum, add_zero]
theorem shiftedLambda_castSucc_eq (col_I : (q : Fin m) → Fin (L_I q) → Fin (m + 2))
    (lam : Fin (m + 2) → K) (q : Fin m) :
    shiftedLambda γ L_I col_I lam q.castSucc = shiftedLambda γ L_I col_I lam q.succ +
      ∑ j : Fin (L_I q), (Pi.single (col_I q j) γ : Fin (m + 2) → K) := by
  rw [shiftedLambda_def, shiftedLambda_def, sum_castSucc_le_split
    (fun a ↦ ∑ j : Fin (L_I a), (Pi.single (col_I a j) γ : Fin (m + 2) → K)) q, add_assoc]

/-- Shifted dynamical parameter $\lambda^{[p]}$ evaluated from a global coloring `col`. -/
def shiftedLambdaOfColor (col : ℕ → Fin (m + 2)) (lam : Fin (m + 2) → K)
    (p : Fin (m + 1)) : Fin (m + 2) → K :=
  shiftedLambda γ L_I (fun q j ↦ col (leftSiteCoord L_I q j)) lam p
theorem shiftedLambdaOfColor_def (col : ℕ → Fin (m + 2)) (lam : Fin (m + 2) → K)
    (p : Fin (m + 1)) : shiftedLambdaOfColor γ L_I col lam p =
      shiftedLambda γ L_I (fun q j ↦ col (leftSiteCoord L_I q j)) lam p := by rfl
@[simp, grind =] theorem shiftedLambdaOfColor_globalColor {L_I L_II : Fin m → ℕ} {L_top : ℕ}
    (col_I : (q : Fin m) → Fin (L_I q) → Fin (m + 2))
    (col_II : (q : Fin m) → Fin (L_II q) → Fin (m + 2))
    (col_top : Fin L_top → Fin (m + 2)) (lam : Fin (m + 2) → K) (p : Fin (m + 1)) :
    shiftedLambdaOfColor γ L_I (globalColor col_I col_II col_top) lam p =
      shiftedLambda γ L_I col_I lam p := by simp [shiftedLambdaOfColor_def]
end ShiftedLam
end MergedAndDynamical
end Papers.arxiv_2412_13561
