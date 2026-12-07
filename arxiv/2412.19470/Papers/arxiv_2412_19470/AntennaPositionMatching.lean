module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingze Ding, Zijian Zhou, Xiaodan Shao,
   Bingli Jiao, Rui Zhang, "Movable Antenna-Aided Near-Field Integrated Sensing and
   Communication", arXiv:2412.19470 (v2), https://arxiv.org/abs/2412.19470, DOI:
   https://doi.org/10.1109/TWC.2025.3584833. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19470.MetricsAndFormulation
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Antenna Position Matching (APM) Algorithm and Port-Permutation Invariance

This module formalizes Section III-C and the matching complexity term $o_2$ of Section III-E of
`arXiv:2412.19470v2` (*Movable Antenna-Aided Near-Field Integrated Sensing and Communication*):
Euclidean movement path weights, total movement distance, the $\widetilde{N}!$ permutation search
space, sequential greedy antenna position matching (Algorithm 4), its exact $\frac{1}{2}(N(N+1) +
M(M+1))$ path-weight evaluation count, an explicit $\widetilde{N} = 3$ array pair showing strict
movement-distance reduction, and C1--C7 feasibility preservation plus exact `jointWSR` invariance
under co-permuted antenna ports.

## Main declarations

- `Papers.arxiv_2412_19470.apmPathWeight`, `totalMovementDist`, `permMovementDist`,
  `card_apmDestinationTuples`, `exists_optimalAPMPerm`.
- `Papers.arxiv_2412_19470.apmAvailableSet`, `greedyAPMIndex`, `greedyAPMPerm`, `greedyAPMDest`,
  `apmAlgorithm4`, `sum_apmAvailableSet_card`, `apmAlgorithm4_eval_count`.
- `Papers.arxiv_2412_19470.vInit3`, `vOpt3`, `totalMovementDist_vInit3_greedy_lt`.
- `Papers.arxiv_2412_19470.IsFeasiblePositionArray.comp_equiv`, `permPortVec`,
  `isFeasibleJoint_comp_perm`, `jointWSR_comp_perm`, `jointWSR_apmAlgorithm4`.

## Source correspondence

- Section III-C, `MA_ISAC.tex:344-398`: `\label{path_weight}`, Figure 2 (`\label{MA_match}`,
  `MA_match.eps.png`), and Algorithm 4.
- Section III-E, `MA_ISAC.tex:424`: matching complexity $o_2 = \mathcal{O}(\frac{1}{2}(N(N+1) +
  M(M+1)))$ under standard Lean axioms.

## Formalization Notes

None in Section III-C.
-/

public section

namespace Papers.arxiv_2412_19470

open Matrix Complex BigOperators
open scoped ComplexOrder ComplexInnerProductSpace

noncomputable section

/-! ### Movement Path Weights, Total Movement Distance, and $\widetilde{N}!$ Search Space -/

/-- Euclidean movement path weight $\omega(p, q) = \|p - q\|_2$ in $\mathbb{R}^3$. -/
def apmPathWeight (p q : EuclideanSpace ℝ (Fin 3)) : ℝ := ‖p - q‖
theorem apmPathWeight_def (p q : EuclideanSpace ℝ (Fin 3)) : apmPathWeight p q = ‖p - q‖ := by rfl
@[simp] theorem apmPathWeight_self (p : EuclideanSpace ℝ (Fin 3)) : apmPathWeight p p = 0 := by
  simp [apmPathWeight_def]

/-- Movement path weights are nonnegative. -/
theorem apmPathWeight_nonneg (p q : EuclideanSpace ℝ (Fin 3)) : 0 ≤ apmPathWeight p q := by
  exact norm_nonneg (p - q)

/-- Movement path weights are symmetric in the initial and destination positions. -/
theorem apmPathWeight_comm (p q : EuclideanSpace ℝ (Fin 3)) :
    apmPathWeight p q = apmPathWeight q p := by simp [apmPathWeight_def, norm_sub_rev]

section ExhaustiveSearch
variable {Ntilde : ℕ}

/-- Total Euclidean movement distance $\sum_i \omega(v^{\mathrm{init}}_i, v^{\mathrm{dest}}_i)$. -/
def totalMovementDist (vInit vDest : Fin Ntilde → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i, apmPathWeight (vInit i) (vDest i)
theorem totalMovementDist_def (vInit vDest : Fin Ntilde → EuclideanSpace ℝ (Fin 3)) :
    totalMovementDist vInit vDest = ∑ i, apmPathWeight (vInit i) (vDest i) := by rfl
@[simp] theorem totalMovementDist_self (v : Fin Ntilde → EuclideanSpace ℝ (Fin 3)) :
    totalMovementDist v v = 0 := by simp [totalMovementDist_def]

/-- Total movement distance is nonnegative. -/
theorem totalMovementDist_nonneg (vInit vDest : Fin Ntilde → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ totalMovementDist vInit vDest := by
  exact Finset.sum_nonneg fun i _ ↦ apmPathWeight_nonneg (vInit i) (vDest i)

/-- Total movement distance induced by assigning antenna $i$ to $v^{\mathrm{opt}}_{\pi(i)}$. -/
def permMovementDist (vInit vOpt : Fin Ntilde → EuclideanSpace ℝ (Fin 3))
    (π : Equiv.Perm (Fin Ntilde)) : ℝ := totalMovementDist vInit (vOpt ∘ π)
theorem permMovementDist_def (vInit vOpt : Fin Ntilde → EuclideanSpace ℝ (Fin 3))
    (π : Equiv.Perm (Fin Ntilde)) :
    permMovementDist vInit vOpt π = totalMovementDist vInit (vOpt ∘ π) := by rfl
@[simp] theorem permMovementDist_refl (vInit vOpt : Fin Ntilde → EuclideanSpace ℝ (Fin 3)) :
    permMovementDist vInit vOpt (Equiv.refl (Fin Ntilde)) = totalMovementDist vInit vOpt := by rfl

private lemma card_apmPermutations (n : ℕ) : Fintype.card (Equiv.Perm (Fin n)) = n.factorial := by
  rw [Fintype.card_perm, Fintype.card_fin]

/-- Any feasible position array with positive minimum separation $D > 0$ is injective. -/
theorem IsFeasiblePositionArray.injective_of_pos {N : ℕ}
    {C_reg : Set (EuclideanSpace ℝ (Fin 3))} {D : ℝ} {pos : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hpos : IsFeasiblePositionArray C_reg D pos) (hD : 0 < D) : Function.Injective pos := by
  intro a a' heq; by_contra hne
  have hsep : D ≤ ‖pos a - pos a'‖ := (isFeasiblePositionArray_iff C_reg D pos).mp hpos |>.2 hne
  rw [heq, sub_self, norm_zero] at hsep; linarith

/-- When `vOpt` is injective, permuting `vOpt` over `Equiv.Perm (Fin Ntilde)` yields exactly
$\widetilde{N}!$ distinct destination position tuples. -/
theorem card_apmDestinationTuples [DecidableEq (Fin Ntilde → EuclideanSpace ℝ (Fin 3))]
    {vOpt : Fin Ntilde → EuclideanSpace ℝ (Fin 3)} (hv : Function.Injective vOpt) :
    (Finset.univ.image fun π : Equiv.Perm (Fin Ntilde) ↦ vOpt ∘ π).card = Ntilde.factorial := by
  have hinj : Function.Injective (fun π : Equiv.Perm (Fin Ntilde) ↦ vOpt ∘ π) := fun _ _ h ↦
    Equiv.ext fun i ↦ hv (congrFun h i)
  rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, card_apmPermutations]

/-- Over `Equiv.Perm (Fin Ntilde)`, there exists an optimal permutation minimizing
`permMovementDist vInit vOpt`. -/
theorem exists_optimalAPMPerm (vInit vOpt : Fin Ntilde → EuclideanSpace ℝ (Fin 3)) :
    ∃ π_star : Equiv.Perm (Fin Ntilde), ∀ π : Equiv.Perm (Fin Ntilde),
      permMovementDist vInit vOpt π_star ≤ permMovementDist vInit vOpt π := by
  obtain ⟨π_star, _, hmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Equiv.Perm (Fin Ntilde)))
      (permMovementDist vInit vOpt) Finset.univ_nonempty
  exact ⟨π_star, fun π ↦ hmin π (Finset.mem_univ π)⟩

end ExhaustiveSearch

/-! ### Sequential Greedy Antenna Position Matching Construction -/

private def greedyChoice {Ntilde : ℕ} (p : EuclideanSpace ℝ (Fin 3))
    (vOpt : Fin Ntilde → EuclideanSpace ℝ (Fin 3)) (S : Finset (Fin Ntilde)) (hS : S.Nonempty) :
    Fin Ntilde := by
  classical
  exact (S.filter fun j ↦ ∀ j' ∈ S, apmPathWeight p (vOpt j) ≤ apmPathWeight p (vOpt j')).min'
    (let ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image S (fun j ↦ apmPathWeight p (vOpt j)) hS
     ⟨j₀, Finset.mem_filter.mpr ⟨hj₀, hmin⟩⟩)

private lemma greedyChoice_spec {Ntilde : ℕ} (p : EuclideanSpace ℝ (Fin 3))
    (vOpt : Fin Ntilde → EuclideanSpace ℝ (Fin 3)) {S : Finset (Fin Ntilde)} (hS : S.Nonempty) :
    greedyChoice p vOpt S hS ∈ S ∧
      ∀ j ∈ S, apmPathWeight p (vOpt (greedyChoice p vOpt S hS)) ≤ apmPathWeight p (vOpt j) := by
  classical exact Finset.mem_filter.mp (Finset.min'_mem _ _)

section SingleArrayGreedy

variable {Ntilde : ℕ} (vInit vOpt : Fin Ntilde → EuclideanSpace ℝ (Fin 3))

/-- Available optimized-position index set $\widetilde{\mathcal{N}}^k$ after $k$ greedy steps. -/
def apmAvailableSet : ℕ → Finset (Fin Ntilde)
  | 0 => Finset.univ
  | k + 1 =>
    let S := apmAvailableSet k
    if hk : k < Ntilde then
      if hS : S.Nonempty then S.erase (greedyChoice (vInit ⟨k, hk⟩) vOpt S hS) else S
    else S

@[simp]
theorem apmAvailableSet_zero : apmAvailableSet vInit vOpt 0 = Finset.univ := by rfl

/-- After $k \le \widetilde{N}$ greedy steps, $\widetilde{N} - k$ candidate indices remain. -/
theorem apmAvailableSet_card {k : ℕ} (hk : k ≤ Ntilde) :
    (apmAvailableSet vInit vOpt k).card = Ntilde - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < Ntilde := Nat.lt_of_succ_le hk
    have hcard : (apmAvailableSet vInit vOpt k).card = Ntilde - k := ih hk_lt.le
    have hS : (apmAvailableSet vInit vOpt k).Nonempty := by rw [← Finset.card_pos, hcard]; omega
    simp only [apmAvailableSet, hk_lt, hS, ↓reduceDIte]
    rw [Finset.card_erase_of_mem (greedyChoice_spec _ _ hS).1, hcard]; omega

/-- At every step $k < \widetilde{N}$, `apmAvailableSet vInit vOpt k` is nonempty. -/
theorem apmAvailableSet_nonempty {k : ℕ} (hk : k < Ntilde) :
    (apmAvailableSet vInit vOpt k).Nonempty := by
  rw [← Finset.card_pos, apmAvailableSet_card vInit vOpt hk.le]; omega

/-- Optimized index $\hat{n} \in \widetilde{\mathcal{N}}^{i}$ selected for movable antenna $i$ by
minimizing movement distance to $v^{\mathrm{init}}_i$, breaking ties by smallest index. -/
def greedyAPMIndex (i : Fin Ntilde) : Fin Ntilde :=
  greedyChoice (vInit i) vOpt (apmAvailableSet vInit vOpt i.val)
    (apmAvailableSet_nonempty vInit vOpt i.isLt)

/-- The index selected at step $i$ belongs to `apmAvailableSet vInit vOpt i.val`. -/
theorem greedyAPMIndex_mem_available (i : Fin Ntilde) :
    greedyAPMIndex vInit vOpt i ∈ apmAvailableSet vInit vOpt i.val := by
  exact (greedyChoice_spec (vInit i) vOpt (apmAvailableSet_nonempty vInit vOpt i.isLt)).1

/-- The index selected at step $i$ minimizes `apmPathWeight (vInit i) (vOpt ·)` over
`apmAvailableSet vInit vOpt i.val`. -/
theorem greedyAPMIndex_le_of_mem (i : Fin Ntilde)
    {j : Fin Ntilde} (hj : j ∈ apmAvailableSet vInit vOpt i.val) :
    apmPathWeight (vInit i) (vOpt (greedyAPMIndex vInit vOpt i)) ≤
      apmPathWeight (vInit i) (vOpt j) := by
  exact (greedyChoice_spec (vInit i) vOpt (apmAvailableSet_nonempty vInit vOpt i.isLt)).2 j hj

/-- Updating the available index set after step $i$ erases `greedyAPMIndex vInit vOpt i`. -/
theorem apmAvailableSet_succ (i : Fin Ntilde) :
    apmAvailableSet vInit vOpt (i.val + 1) =
      (apmAvailableSet vInit vOpt i.val).erase (greedyAPMIndex vInit vOpt i) := by
  have hS := apmAvailableSet_nonempty vInit vOpt i.isLt
  simp only [apmAvailableSet, i.isLt, hS, ↓reduceDIte]; rfl

/-- After all $\widetilde{N}$ antennas have been matched, no available indices remain. -/
@[simp]
theorem apmAvailableSet_last : apmAvailableSet vInit vOpt Ntilde = ∅ := by
  rw [← Finset.card_eq_zero, apmAvailableSet_card vInit vOpt le_rfl, Nat.sub_self]

private lemma mem_apmAvailableSet_iff {k : ℕ} (hk : k ≤ Ntilde) (j : Fin Ntilde) :
    j ∈ apmAvailableSet vInit vOpt k ↔
      ∀ (m : ℕ) (hm : m < k), j ≠ greedyAPMIndex vInit vOpt ⟨m, hm.trans_le hk⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < Ntilde := Nat.lt_of_succ_le hk
    rw [apmAvailableSet_succ vInit vOpt ⟨k, hk_lt⟩, Finset.mem_erase, ih hk_lt.le]
    exact ⟨fun ⟨hne, hp⟩ m hm ↦ (Nat.lt_succ_iff_lt_or_eq.mp hm).elim (hp m) (· ▸ hne),
      fun hall ↦ ⟨hall k (Nat.lt_succ_self k), fun m hm ↦ hall m (Nat.lt_succ_of_lt hm)⟩⟩

/-- Sequential greedy selection is injective on `Fin Ntilde`. -/
theorem greedyAPMIndex_injective : Function.Injective (greedyAPMIndex vInit vOpt) := by
  intro i₁ i₂ heq
  rcases lt_trichotomy i₁.val i₂.val with hlt | hval | hgt
  · have hmem := greedyAPMIndex_mem_available vInit vOpt i₂
    exact absurd heq.symm ((mem_apmAvailableSet_iff vInit vOpt i₂.isLt.le _).mp hmem i₁.val hlt)
  · exact Fin.ext hval
  · have hmem := greedyAPMIndex_mem_available vInit vOpt i₁
    exact absurd heq ((mem_apmAvailableSet_iff vInit vOpt i₁.isLt.le _).mp hmem i₂.val hgt)

/-- Bijection in `Equiv.Perm (Fin Ntilde)` induced by `greedyAPMIndex`. -/
def greedyAPMPerm : Equiv.Perm (Fin Ntilde) :=
  Equiv.ofBijective (greedyAPMIndex vInit vOpt)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨greedyAPMIndex_injective vInit vOpt, rfl⟩)
@[simp] theorem greedyAPMPerm_apply (i : Fin Ntilde) :
    greedyAPMPerm vInit vOpt i = greedyAPMIndex vInit vOpt i := by rfl

/-- Destination position array $v^{\mathrm{dest}}_i = v^{\mathrm{opt}}_{\hat{n}(i)}$ from greedy
matching. -/
def greedyAPMDest (i : Fin Ntilde) : EuclideanSpace ℝ (Fin 3) := vOpt (greedyAPMIndex vInit vOpt i)
@[simp] theorem greedyAPMDest_apply (i : Fin Ntilde) :
    greedyAPMDest vInit vOpt i = vOpt (greedyAPMIndex vInit vOpt i) := by rfl
theorem greedyAPMDest_eq_comp_perm :
    greedyAPMDest vInit vOpt = vOpt ∘ greedyAPMPerm vInit vOpt := by rfl

end SingleArrayGreedy

/-! ### Dual-Array Algorithm 4, Path-Weight Evaluation Count, and $\widetilde{N} = 3$ Example -/

private lemma sum_sub_val_mul_two : ∀ n : ℕ, (∑ i : Fin n, (n - i.val)) * 2 = n * (n + 1)
  | 0 => by simp
  | n + 1 => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub, add_mul,
      sum_sub_val_mul_two n]; ring

/-- Candidate path-weight evaluations across $\widetilde{N}$ greedy stages sum to
$\widetilde{N}(\widetilde{N} + 1) / 2$. -/
theorem sum_apmAvailableSet_card {Ntilde : ℕ}
    (vInit vOpt : Fin Ntilde → EuclideanSpace ℝ (Fin 3)) :
    ∑ i : Fin Ntilde, (apmAvailableSet vInit vOpt i.val).card = Ntilde * (Ntilde + 1) / 2 := by
  have hcongr : ∑ i : Fin Ntilde, (apmAvailableSet vInit vOpt i.val).card =
      ∑ i : Fin Ntilde, (Ntilde - i.val) :=
    Finset.sum_congr rfl fun i _ ↦ apmAvailableSet_card vInit vOpt i.isLt.le
  rw [hcongr, ← sum_sub_val_mul_two Ntilde, Nat.mul_div_cancel _ (by decide)]

section DualArrayGreedy
variable {N M : ℕ} (tInit : Fin N → EuclideanSpace ℝ (Fin 3))
  (rInit : Fin M → EuclideanSpace ℝ (Fin 3)) (tOpt : Fin N → EuclideanSpace ℝ (Fin 3))
  (rOpt : Fin M → EuclideanSpace ℝ (Fin 3))

/-- Separate sequential greedy matching for the $N$ transmit and $M$ receive MA arrays. -/
def apmAlgorithm4 : (Fin N → EuclideanSpace ℝ (Fin 3)) × (Fin M → EuclideanSpace ℝ (Fin 3)) :=
  (greedyAPMDest tInit tOpt, greedyAPMDest rInit rOpt)
theorem apmAlgorithm4_def :
    apmAlgorithm4 tInit rInit tOpt rOpt = (greedyAPMDest tInit tOpt, greedyAPMDest rInit rOpt) := by
  rfl
@[simp] theorem apmAlgorithm4_fst :
    (apmAlgorithm4 tInit rInit tOpt rOpt).1 = greedyAPMDest tInit tOpt := by rfl
@[simp] theorem apmAlgorithm4_snd :
    (apmAlgorithm4 tInit rInit tOpt rOpt).2 = greedyAPMDest rInit rOpt := by rfl

/-- Combined candidate path-weight evaluations across $N$ transmit and $M$ receive MAs equal
$\frac{1}{2} N(N+1) + \frac{1}{2} M(M+1)$. -/
theorem apmAlgorithm4_eval_count :
    (∑ i : Fin N, (apmAvailableSet tInit tOpt i.val).card) +
      (∑ m : Fin M, (apmAvailableSet rInit rOpt m.val).card) =
      N * (N + 1) / 2 + M * (M + 1) / 2 := by
  rw [sum_apmAvailableSet_card, sum_apmAvailableSet_card]

end DualArrayGreedy

/-- Whenever `vOpt` permutes an injective initial array `vInit` via `∀ i, vOpt (σ i) = vInit i`,
greedy matching recovers `vInit` with zero movement distance. -/
theorem greedyAPMDest_eq_self_of_perm {Ntilde : ℕ}
    {vInit vOpt : Fin Ntilde → EuclideanSpace ℝ (Fin 3)}
    (hvInit : Function.Injective vInit) (σ : Equiv.Perm (Fin Ntilde))
    (hσ : ∀ i : Fin Ntilde, vOpt (σ i) = vInit i) : greedyAPMDest vInit vOpt = vInit := by
  have hvOpt : Function.Injective vOpt := fun a b hab ↦ by
    have ha := hσ (σ.symm a); have hb := hσ (σ.symm b)
    rw [σ.apply_symm_apply] at ha hb
    exact σ.symm.injective (hvInit (ha.symm.trans (hab.trans hb)))
  have hidx : ∀ (n : ℕ) (hn : n < Ntilde), greedyAPMIndex vInit vOpt ⟨n, hn⟩ = σ ⟨n, hn⟩ := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      have hmem : σ ⟨n, hn⟩ ∈ apmAvailableSet vInit vOpt n := by
        rw [mem_apmAvailableSet_iff vInit vOpt hn.le]; intro m hm; rw [ih m hm (hm.trans hn)]
        exact fun heq ↦ ne_of_gt hm (Fin.mk.inj (σ.injective heq))
      have hle := greedyAPMIndex_le_of_mem vInit vOpt ⟨n, hn⟩ hmem
      rw [hσ ⟨n, hn⟩, apmPathWeight_self] at hle
      have hzero : ‖vInit ⟨n, hn⟩ - vOpt (greedyAPMIndex vInit vOpt ⟨n, hn⟩)‖ = 0 :=
        le_antisymm hle (apmPathWeight_nonneg _ _)
      exact hvOpt ((sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm.trans (hσ ⟨n, hn⟩).symm)
  ext i c; rw [greedyAPMDest_apply, hidx i.val i.isLt, hσ i]

private def xAxisUnit : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (Pi.single (0 : Fin 3) (1 : ℝ))

private lemma apmPathWeight_smul_xAxisUnit (a b : ℝ) :
    apmPathWeight (a • xAxisUnit) (b • xAxisUnit) = |a - b| := by
  have hsq : ‖xAxisUnit‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [xAxisUnit]
  have hnorm : ‖xAxisUnit‖ = 1 := by nlinarith [norm_nonneg xAxisUnit]
  rw [apmPathWeight_def, ← sub_smul, norm_smul, hnorm, mul_one, Real.norm_eq_abs]

/-- Explicit 3-antenna initial array $[(0,0,0), (10,0,0), (20,0,0)]$ in $\mathbb{R}^3$. -/
def vInit3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := ((10 : ℝ) * (i.val : ℝ)) • xAxisUnit

/-- Explicit 3-antenna optimized array $[(20,0,0), (0,0,0), (10,0,0)]$ in $\mathbb{R}^3$. -/
def vOpt3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  ((10 : ℝ) * ((i + 2 : Fin 3).val : ℝ)) • xAxisUnit

/-- Without position matching, moving `vInit3` directly to `vOpt3` incurs total distance $40$. -/
theorem totalMovementDist_vInit3_vOpt3 : totalMovementDist vInit3 vOpt3 = 40 := by
  rw [totalMovementDist_def, Fin.sum_univ_three]
  simp only [vInit3, vOpt3, apmPathWeight_smul_xAxisUnit]; norm_num

/-- With greedy position matching on `(vInit3, vOpt3)`, total movement distance is $0$. -/
theorem totalMovementDist_vInit3_greedyAPMDest :
    totalMovementDist vInit3 (greedyAPMDest vInit3 vOpt3) = 0 := by
  have hinj : Function.Injective vInit3 := fun i j hij ↦ by
    have h0 : apmPathWeight (vInit3 i) (vInit3 j) = 0 := by rw [hij, apmPathWeight_self]
    rw [vInit3, vInit3, apmPathWeight_smul_xAxisUnit, abs_eq_zero] at h0
    exact Fin.ext (Nat.cast_injective (by linarith : (i.val : ℝ) = (j.val : ℝ)))
  have hperm : ∀ i : Fin 3, vOpt3 (Equiv.addRight (1 : Fin 3) i) = vInit3 i := fun i ↦ by
    fin_cases i <;> rfl
  rw [greedyAPMDest_eq_self_of_perm hinj (Equiv.addRight 1) hperm, totalMovementDist_self]

/-- On `(vInit3, vOpt3)`, greedy APM strictly reduces the total movement distance (`0 < 40`). -/
theorem totalMovementDist_vInit3_greedy_lt :
    totalMovementDist vInit3 (greedyAPMDest vInit3 vOpt3) < totalMovementDist vInit3 vOpt3 := by
  rw [totalMovementDist_vInit3_greedyAPMDest, totalMovementDist_vInit3_vOpt3]; norm_num

/-! ### Feasibility Preservation and Port-Matched `jointWSR` Permutation Invariance -/

/-- Permuting a feasible MA position array along `π : Equiv.Perm (Fin N)` preserves moving-region
containment and minimum inter-antenna distance $D$. -/
theorem IsFeasiblePositionArray.comp_equiv {N : ℕ}
    {C_reg : Set (EuclideanSpace ℝ (Fin 3))} {D : ℝ} {pos : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hpos : IsFeasiblePositionArray C_reg D pos) (π : Equiv.Perm (Fin N)) :
    IsFeasiblePositionArray C_reg D (pos ∘ π) := by
  obtain ⟨hreg, hsep⟩ := (isFeasiblePositionArray_iff C_reg D pos).mp hpos
  exact (isFeasiblePositionArray_iff _ _ _).mpr
    ⟨fun a ↦ hreg (π a), fun a a' hne ↦ hsep (π.injective.ne hne)⟩

/-- Sequential greedy destination matching preserves MA array feasibility. -/
theorem IsFeasiblePositionArray.greedyAPMDest {Ntilde : ℕ}
    {C_reg : Set (EuclideanSpace ℝ (Fin 3))} {D : ℝ}
    (vInit : Fin Ntilde → EuclideanSpace ℝ (Fin 3))
    {vOpt : Fin Ntilde → EuclideanSpace ℝ (Fin 3)}
    (hvOpt : IsFeasiblePositionArray C_reg D vOpt) :
    IsFeasiblePositionArray C_reg D (greedyAPMDest vInit vOpt) := by
  rw [greedyAPMDest_eq_comp_perm]; exact hvOpt.comp_equiv (greedyAPMPerm vInit vOpt)

/-- Reindexing of an antenna-port vector $x \in \mathbb{C}^m$ along $\pi \in \mathfrak{S}_m$. -/
def permPortVec {m : Type*} (π : Equiv.Perm m) (x : EuclideanSpace ℂ m) : EuclideanSpace ℂ m :=
  WithLp.toLp 2 (x.ofLp ∘ π)
theorem permPortVec_def {m : Type*} (π : Equiv.Perm m) (x : EuclideanSpace ℂ m) :
    permPortVec π x = WithLp.toLp 2 (x.ofLp ∘ π) := by rfl
@[simp] theorem permPortVec_ofLp_apply {m : Type*} (π : Equiv.Perm m) (x : EuclideanSpace ℂ m)
    (i : m) : (permPortVec π x).ofLp i = x.ofLp (π i) := by rfl

@[simp]
theorem norm_sq_permPortVec {m : Type*} [Fintype m] (π : Equiv.Perm m) (x : EuclideanSpace ℂ m) :
    ‖permPortVec π x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact Equiv.sum_comp π fun i ↦ ‖x.ofLp i‖ ^ 2

@[simp]
theorem inner_permPortVec {m : Type*} [Fintype m] (π : Equiv.Perm m) (x y : EuclideanSpace ℂ m) :
    inner ℂ (permPortVec π x) (permPortVec π y) = inner ℂ x y := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Equiv.sum_comp π fun i ↦ inner ℂ (x.ofLp i) (y.ofLp i)

private lemma outerProd_permPortVec {m n : Type*} (π₁ : Equiv.Perm m) (π₂ : Equiv.Perm n)
    (x : EuclideanSpace ℂ m) (y : EuclideanSpace ℂ n) :
    outerProd (permPortVec π₁ x) (permPortVec π₂ y) = (outerProd x y).submatrix π₁ π₂ := by
  ext i j; simp

private lemma trace_submatrix_perm {m : Type*} [Fintype m] (π : Equiv.Perm m)
    (Q : Matrix m m ℂ) : (Q.submatrix π π).trace = Q.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp π fun i ↦ Q i i

private lemma quadForm_submatrix_perm {m : Type*} [Fintype m] (π : Equiv.Perm m)
    (Q : Matrix m m ℂ) (u : EuclideanSpace ℂ m) :
    quadForm (Q.submatrix π π) (permPortVec π u) = quadForm Q u := by
  rw [quadForm_def, quadForm_def]; congr 1
  have hmul : (Q.submatrix π π) *ᵥ (permPortVec π u).ofLp = (Q *ᵥ u.ofLp) ∘ π := by
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, permPortVec_ofLp_apply,
      Function.comp_apply]
    exact Equiv.sum_comp π fun j ↦ Q (π i) j * u.ofLp j
  rw [hmul]; simp only [dotProduct, Pi.star_apply, permPortVec_ofLp_apply, Function.comp_apply]
  exact Equiv.sum_comp π fun i ↦ star (u.ofLp i) * (Q *ᵥ u.ofLp) i

private lemma submatrix_conjTranspose_perm {m n : Type*} (π₁ : Equiv.Perm m) (π₂ : Equiv.Perm n)
    (A : Matrix m n ℂ) : (A.submatrix π₁ π₂)ᴴ = Aᴴ.submatrix π₂ π₁ := by ext; rfl

section FeasibilityPerm
variable {N M K J L : ℕ} {P_D_max P_U_max : ℝ}
  {u : Fin L → EuclideanSpace ℂ (Fin M)} {b : Fin J → EuclideanSpace ℂ (Fin M)}
  {S : Fin L → Matrix (Fin N) (Fin N) ℂ} {w : Fin K → EuclideanSpace ℂ (Fin N)} {p : Fin J → ℝ}

/-- Co-permuting receive ports by $\pi_{\mathrm{r}}$ and transmit ports by $\pi_{\mathrm{t}}$
preserves inner-layer feasibility C1--C4. -/
theorem isFeasibleInner_comp_perm (hfeas : IsFeasibleInner P_D_max P_U_max u b S w p)
    (π_t : Equiv.Perm (Fin N)) (π_r : Equiv.Perm (Fin M)) :
    IsFeasibleInner P_D_max P_U_max
      (fun l ↦ permPortVec π_r (u l)) (fun j ↦ permPortVec π_r (b j))
      (fun l ↦ (S l).submatrix π_t π_t) (fun k ↦ permPortVec π_t (w k)) p := by
  obtain ⟨hu, hb, hDL, hp⟩ := (isFeasibleInner_iff P_D_max P_U_max u b S w p).mp hfeas
  obtain ⟨hS, hpow⟩ := (isFeasibleDLBeamforming_iff P_D_max S w).mp hDL
  rw [isFeasibleInner_iff]; refine ⟨?_, ?_, ?_, hp⟩
  · rw [isUnitNormFamily_iff] at hu ⊢; intro l; rw [norm_sq_permPortVec, hu l]
  · rw [isUnitNormFamily_iff] at hb ⊢; intro j; rw [norm_sq_permPortVec, hb j]
  · rw [isFeasibleDLBeamforming_iff]; refine ⟨fun l ↦ (hS l).submatrix π_t, ?_⟩
    simpa only [trace_submatrix_perm, norm_sq_permPortVec] using hpow

/-- Co-permuting receive ports by $\pi_{\mathrm{r}}$ and transmit ports by $\pi_{\mathrm{t}}$
preserves full joint feasibility C1--C7. -/
theorem isFeasibleJoint_comp_perm {C_t C_r : Set (EuclideanSpace ℝ (Fin 3))} {D : ℝ}
    {t : Fin N → EuclideanSpace ℝ (Fin 3)} {r : Fin M → EuclideanSpace ℝ (Fin 3)}
    (hfeas : IsFeasibleJoint C_t C_r D P_D_max P_U_max u b S w p t r)
    (π_t : Equiv.Perm (Fin N)) (π_r : Equiv.Perm (Fin M)) :
    IsFeasibleJoint C_t C_r D P_D_max P_U_max
      (fun l ↦ permPortVec π_r (u l)) (fun j ↦ permPortVec π_r (b j))
      (fun l ↦ (S l).submatrix π_t π_t) (fun k ↦ permPortVec π_t (w k)) p (t ∘ π_t) (r ∘ π_r) := by
  obtain ⟨hin, ht, hr⟩ := (isFeasibleJoint_iff C_t C_r D P_D_max P_U_max u b S w p t r).mp hfeas
  exact (isFeasibleJoint_iff _ _ _ _ _ _ _ _ _ _ _ _).mpr
    ⟨isFeasibleInner_comp_perm hin π_t π_r, ht.comp_equiv π_t, hr.comp_equiv π_r⟩

end FeasibilityPerm

private lemma interfCov_submatrix {N M J : ℕ} (s : Finset (Fin J))
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (A : Matrix (Fin M) (Fin N) ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) (p : Fin J → ℝ) (sigmaBS_sq : ℝ)
    (π_t : Equiv.Perm (Fin N)) (π_r : Equiv.Perm (Fin M)) :
    (∑ i ∈ s, (p i : ℂ) • outerProd (permPortVec π_r (f i)) (permPortVec π_r (f i))) +
        A.submatrix π_r π_t * R.submatrix π_t π_t * (A.submatrix π_r π_t)ᴴ +
        (sigmaBS_sq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) =
      ((∑ i ∈ s, (p i : ℂ) • outerProd (f i) (f i)) + A * R * Aᴴ +
        (sigmaBS_sq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).submatrix π_r π_r := by
  rw [submatrix_conjTranspose_perm, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  ext m n; simp [Matrix.sum_apply, Matrix.one_apply, π_r.injective.eq_iff]

/-- Simultaneous permutation of channels and beamformers/covariances leaves `weightedSumRate`
unchanged. -/
theorem weightedSumRate_comp_perm {N M K J L : ℕ} (wS : Fin L → ℝ) (wU : Fin J → ℝ)
    (wD : Fin K → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ) (sigmaBS_sq : ℝ)
    (sigmaD_sq : Fin K → ℝ) (u : Fin L → EuclideanSpace ℂ (Fin M))
    (b : Fin J → EuclideanSpace ℂ (Fin M)) (S : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → EuclideanSpace ℂ (Fin N)) (p : Fin J → ℝ) (π_t : Equiv.Perm (Fin N))
    (π_r : Equiv.Perm (Fin M)) :
    weightedSumRate wS wU wD
        (fun j ↦ permPortVec π_r (f j)) (fun k ↦ permPortVec π_t (h k))
        (fun l ↦ (G l).submatrix π_r π_t) (H_SI.submatrix π_r π_t) sigmaBS_sq sigmaD_sq
        (fun l ↦ permPortVec π_r (u l)) (fun j ↦ permPortVec π_r (b j))
        (fun l ↦ (S l).submatrix π_t π_t) (fun k ↦ permPortVec π_t (w k)) p =
      weightedSumRate wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b S w p := by
  have hR : txCovariance (fun l ↦ (S l).submatrix π_t π_t) (fun k ↦ permPortVec π_t (w k)) =
      (txCovariance S w).submatrix π_t π_t := by ext r c; simp [txCovariance_def, Matrix.sum_apply]
  rw [weightedSumRate_def, weightedSumRate_def]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hAl : sensingInterfChannel (fun i ↦ (G i).submatrix π_r π_t) (H_SI.submatrix π_r π_t) l =
        (sensingInterfChannel G H_SI l).submatrix π_r π_t := by
      ext m n; simp [sensingInterfChannel_def, Matrix.sum_apply]
    rw [sensingRate_def, sensingRate_def, sensingSINR_def, sensingSINR_def, sensingInterfCov_def,
      sensingInterfCov_def, hR, hAl, interfCov_submatrix, submatrix_conjTranspose_perm,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, quadForm_submatrix_perm,
      quadForm_submatrix_perm]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hA : totalEchoChannel (fun l ↦ (G l).submatrix π_r π_t) (H_SI.submatrix π_r π_t) =
        (totalEchoChannel G H_SI).submatrix π_r π_t := by
      ext m n; simp [totalEchoChannel_def, Matrix.sum_apply]
    rw [ulRate_def, ulRate_def, ulSINR_def, ulSINR_def, ulInterfCov_def, ulInterfCov_def, hR, hA,
      interfCov_submatrix, outerProd_permPortVec, quadForm_submatrix_perm, quadForm_submatrix_perm]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dlRate_def, dlRate_def, dlSINR_def, dlSINR_def]
    simp only [inner_permPortVec, quadForm_submatrix_perm]

section JointPermInvariance
variable {N M K J L : ℕ} (lam rhoSI : ℝ) (rhoD : Fin K → ℂ) (rhoU : Fin J → ℂ) (rhoS : Fin L → ℂ)
  (qD : Fin K → EuclideanSpace ℝ (Fin 3)) (qU : Fin J → EuclideanSpace ℝ (Fin 3))
  (qS : Fin L → EuclideanSpace ℝ (Fin 3)) (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
  (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ)
  (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
  (S : Fin L → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → EuclideanSpace ℂ (Fin N)) (p : Fin J → ℝ)

/-- Permuting the transmit MA array by $\pi_{\mathrm{t}}$ and the receive MA array by
$\pi_{\mathrm{r}}$ while co-permuting $(\mathbf{u}, \mathbf{b}, \mathbf{S}, \mathbf{w})$ along the
same port bijections preserves `jointWSR` with exact equality. -/
theorem jointWSR_comp_perm
    (t : Fin N → EuclideanSpace ℝ (Fin 3)) (r : Fin M → EuclideanSpace ℝ (Fin 3))
    (π_t : Equiv.Perm (Fin N)) (π_r : Equiv.Perm (Fin M)) :
    jointWSR lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
        (fun l ↦ permPortVec π_r (u l)) (fun j ↦ permPortVec π_r (b j))
        (fun l ↦ (S l).submatrix π_t π_t) (fun k ↦ permPortVec π_t (w k)) p (t ∘ π_t) (r ∘ π_r) =
      jointWSR lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq u b S w p t r := by
  have hul : (fun j ↦ ulChannel lam (rhoU j) (qU j) (r ∘ π_r)) =
      fun j ↦ permPortVec π_r (ulChannel lam (rhoU j) (qU j) r) := by ext j m; simp
  have hdl : (fun k ↦ dlChannel lam (rhoD k) (qD k) (t ∘ π_t)) =
      fun k ↦ permPortVec π_t (dlChannel lam (rhoD k) (qD k) t) := by ext k n; simp
  have hG : (fun l ↦ sensingChannel lam (rhoS l) (qS l) (t ∘ π_t) (r ∘ π_r)) =
      fun l ↦ (sensingChannel lam (rhoS l) (qS l) t r).submatrix π_r π_t := by ext l m n; simp
  have hSI : siChannel lam rhoSI (t ∘ π_t) (r ∘ π_r) =
      (siChannel lam rhoSI t r).submatrix π_r π_t := by ext m n; simp
  rw [jointWSR_def, jointWSR_def, hul, hdl, hG, hSI]
  exact weightedSumRate_comp_perm wS wU wD _ _ _ _ sigmaBS_sq sigmaD_sq u b S w p π_t π_r

/-- Applying `apmAlgorithm4` to `(tOpt, rOpt)` and co-permuting $(\mathbf{u}, \mathbf{b},
\mathbf{S}, \mathbf{w})$ via `(greedyAPMPerm tInit tOpt, greedyAPMPerm rInit rOpt)` preserves
`jointWSR` with exact equality. -/
theorem jointWSR_apmAlgorithm4
    (tInit tOpt : Fin N → EuclideanSpace ℝ (Fin 3))
    (rInit rOpt : Fin M → EuclideanSpace ℝ (Fin 3)) :
    jointWSR lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
        (fun l ↦ permPortVec (greedyAPMPerm rInit rOpt) (u l))
        (fun j ↦ permPortVec (greedyAPMPerm rInit rOpt) (b j))
        (fun l ↦ (S l).submatrix (greedyAPMPerm tInit tOpt) (greedyAPMPerm tInit tOpt))
        (fun k ↦ permPortVec (greedyAPMPerm tInit tOpt) (w k)) p
        (apmAlgorithm4 tInit rInit tOpt rOpt).1 (apmAlgorithm4 tInit rInit tOpt rOpt).2 =
      jointWSR lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
        u b S w p tOpt rOpt := by
  simp only [apmAlgorithm4_fst, apmAlgorithm4_snd, greedyAPMDest_eq_comp_perm]
  exact jointWSR_comp_perm lam rhoSI rhoD rhoU rhoS qD qU qS wS wU wD sigmaBS_sq sigmaD_sq
    u b S w p tOpt rOpt _ _

end JointPermInvariance

end

end Papers.arxiv_2412_19470
