module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengmeng Gao, Dun Zhou, "Dynamics of a
   class of time-period strongly 2-cooperative system: Integer-valued Lyapunov function and
   embedding property of limit sets", arXiv:2401.08137, https://arxiv.org/abs/2401.08137, DOI:
   https://doi.org/10.1016/j.jde.2025.01.004. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08137.ExtremalSignVariation

/-!
# Single-Zero Perturbation Formula on Sign-Variation Boundaries

This module formalizes the single-zero perturbation analysis from the proof of Proposition 3.3
(`main.tex` L785–809), characterizing `sigma y` for perturbations `y ∈ nonZeroSet` near a
single-zero vector `x₀ ∉ Λ` with `x₀ i = 0` and `x₀ j ≠ 0` for all `j ≠ i`.

## Main declarations

- `Papers.«arxiv-2401.08137».single_zero_perturbation`: proves `sigmaMin x₀ + 2 = sigmaMax x₀`
  and characterizes when `sigma y = sigmaMin x₀` vs `sigma y = sigmaMax x₀` via the sign of
  `feedbackSign i * y i * x₀ (ODE.cyclicPrev i)`.

## Source correspondence

Corresponds to `main.tex` (`\label{th-monotone of NmM}`,
L785–809): `single_zero_perturbation`.

## Formalization notes

- `\label{th-monotone of NmM}` (`main.tex` L785–809): the second branch repeats
  `x^0_{i-1} x^0_{i+1} > 0` for `i = 1, n` verbatim as for `2 ≤ i ≤ n - 1`; lying outside
  $\Lambda$ at `i = 0` or `i = n - 1` (`3 ≤ n`) requires `x₀_{i-1} x₀_{i+1} < 0`
  (`δ_i δ_{i+1} = -1`). Requiring `x₀ ≠ 0` excludes the degenerate case `n = 1`, `x₀ = ![0]`.
-/

public section

namespace Papers.arxiv_2401_08137

open Filter Function Set Topology

section SingleZeroPerturbation

variable {n : ℕ} [NeZero n]

private lemma single_zero_sigma_diff {x₀ y z : Fin n → ℝ} {i : Fin n}
    (hx₀_ne : ∀ j : Fin n, j ≠ i → x₀ j ≠ 0)
    (hne_nk : ODE.cyclicNext i ≠ i)
    (hprev_nz : x₀ (ODE.cyclicPrev i) ≠ 0) (hnext_nz : x₀ (ODE.cyclicNext i) ≠ 0)
    (hprod_pos : 0 < feedbackSign i * feedbackSign (ODE.cyclicNext i) *
      x₀ (ODE.cyclicNext i) * x₀ (ODE.cyclicPrev i))
    (hy_O : y ∈ nonZeroSet) (hz_O : z ∈ nonZeroSet)
    (hy_pres : PreservesNonzeroSigns x₀ y) (hz_pres : PreservesNonzeroSigns x₀ z)
    (hy_pos : 0 < feedbackSign i * y i * x₀ (ODE.cyclicPrev i))
    (hz_neg : feedbackSign i * z i * x₀ (ODE.cyclicPrev i) < 0) :
    sigma z = sigma y + 2 := by
  rw [sigma_eq_card_le_zero_of_mem_nonZeroSet hy_O,
    sigma_eq_card_le_zero_of_mem_nonZeroSet hz_O]
  have hyp : 0 < x₀ (ODE.cyclicPrev i) * y (ODE.cyclicPrev i) := hy_pres.apply hprev_nz
  have hzp : 0 < x₀ (ODE.cyclicPrev i) * z (ODE.cyclicPrev i) := hz_pres.apply hprev_nz
  have hyn : 0 < x₀ (ODE.cyclicNext i) * y (ODE.cyclicNext i) := hy_pres.apply hnext_nz
  have hzn : 0 < x₀ (ODE.cyclicNext i) * z (ODE.cyclicNext i) := hz_pres.apply hnext_nz
  have hsign_agree : ∀ j : Fin n, j ≠ i → 0 < y j * z j := fun j hji ↦ by
    have hxj : x₀ j ≠ 0 := hx₀_ne j hji
    have hmul : x₀ j ^ 2 * (y j * z j) = (x₀ j * y j) * (x₀ j * z j) := by ring
    have hp : 0 < x₀ j ^ 2 * (y j * z j) := by
      rw [hmul]; exact mul_pos (hy_pres.apply hxj) (hz_pres.apply hxj)
    exact (mul_pos_iff.mp hp).elim (fun h ↦ h.2)
      (fun h ↦ absurd h.1 (sq_pos_of_ne_zero hxj).not_gt)
  have hy_e1_neg : ¬ feedbackSign i * y i * y (ODE.cyclicPrev i) ≤ 0 := by
    have hmul : (x₀ (ODE.cyclicPrev i) ^ 2) * (feedbackSign i * y i * y (ODE.cyclicPrev i)) =
        (x₀ (ODE.cyclicPrev i) * y (ODE.cyclicPrev i)) *
          (feedbackSign i * y i * x₀ (ODE.cyclicPrev i)) := by ring
    have hpos : 0 < (x₀ (ODE.cyclicPrev i) ^ 2) *
        (feedbackSign i * y i * y (ODE.cyclicPrev i)) := by rw [hmul]; exact mul_pos hyp hy_pos
    exact not_le.mpr ((mul_pos_iff.mp hpos).elim (fun h ↦ h.2)
      (fun h ↦ absurd h.1 (sq_pos_of_ne_zero hprev_nz).not_gt))
  have hy_e2_neg : ¬ feedbackSign (ODE.cyclicNext i) * y (ODE.cyclicNext i) *
      y (ODE.cyclicPrev (ODE.cyclicNext i)) ≤ 0 := by
    rw [ODE.cyclicPrev_cyclicNext]
    have hmul : (x₀ (ODE.cyclicNext i) * y (ODE.cyclicNext i)) *
        (feedbackSign i * feedbackSign (ODE.cyclicNext i) *
          x₀ (ODE.cyclicNext i) * x₀ (ODE.cyclicPrev i)) *
        (feedbackSign i * y i * x₀ (ODE.cyclicPrev i)) =
        (x₀ (ODE.cyclicNext i) ^ 2 * x₀ (ODE.cyclicPrev i) ^ 2) *
          (feedbackSign (ODE.cyclicNext i) * y (ODE.cyclicNext i) * y i) := by
      calc _ = (feedbackSign i * feedbackSign i) *
              (x₀ (ODE.cyclicNext i) ^ 2 * x₀ (ODE.cyclicPrev i) ^ 2) *
              (feedbackSign (ODE.cyclicNext i) * y (ODE.cyclicNext i) * y i) := by ring
        _ = _ := by rw [feedbackSign_mul_self, one_mul]
    have hpos : 0 < (x₀ (ODE.cyclicNext i) ^ 2 * x₀ (ODE.cyclicPrev i) ^ 2) *
        (feedbackSign (ODE.cyclicNext i) * y (ODE.cyclicNext i) * y i) := by
      rw [← hmul]; exact mul_pos (mul_pos hyn hprod_pos) hy_pos
    exact not_le.mpr ((mul_pos_iff.mp hpos).elim (fun h ↦ h.2)
      (fun h ↦ absurd h.1 (mul_pos (sq_pos_of_ne_zero hnext_nz)
        (sq_pos_of_ne_zero hprev_nz)).not_gt))
  have hz_e1_pos : feedbackSign i * z i * z (ODE.cyclicPrev i) ≤ 0 := by
    have hmul : (x₀ (ODE.cyclicPrev i) ^ 2) * (feedbackSign i * z i * z (ODE.cyclicPrev i)) =
        (x₀ (ODE.cyclicPrev i) * z (ODE.cyclicPrev i)) *
          (feedbackSign i * z i * x₀ (ODE.cyclicPrev i)) := by ring
    have hneg :
        (x₀ (ODE.cyclicPrev i) ^ 2) * (feedbackSign i * z i * z (ODE.cyclicPrev i)) < 0 := by
      rw [hmul]; exact mul_neg_of_pos_of_neg hzp hz_neg
    exact (mul_neg_iff.mp hneg).elim (fun h ↦ h.2.le)
      (fun h ↦ absurd h.1 (sq_pos_of_ne_zero hprev_nz).not_gt)
  have hz_e2_pos : feedbackSign (ODE.cyclicNext i) * z (ODE.cyclicNext i) *
      z (ODE.cyclicPrev (ODE.cyclicNext i)) ≤ 0 := by
    rw [ODE.cyclicPrev_cyclicNext]
    have hmul : (x₀ (ODE.cyclicNext i) * z (ODE.cyclicNext i)) *
        (feedbackSign i * feedbackSign (ODE.cyclicNext i) *
          x₀ (ODE.cyclicNext i) * x₀ (ODE.cyclicPrev i)) *
        (feedbackSign i * z i * x₀ (ODE.cyclicPrev i)) =
        (x₀ (ODE.cyclicNext i) ^ 2 * x₀ (ODE.cyclicPrev i) ^ 2) *
          (feedbackSign (ODE.cyclicNext i) * z (ODE.cyclicNext i) * z i) := by
      calc _ = (feedbackSign i * feedbackSign i) *
              (x₀ (ODE.cyclicNext i) ^ 2 * x₀ (ODE.cyclicPrev i) ^ 2) *
              (feedbackSign (ODE.cyclicNext i) * z (ODE.cyclicNext i) * z i) := by ring
        _ = _ := by rw [feedbackSign_mul_self, one_mul]
    have hneg : (x₀ (ODE.cyclicNext i) ^ 2 * x₀ (ODE.cyclicPrev i) ^ 2) *
        (feedbackSign (ODE.cyclicNext i) * z (ODE.cyclicNext i) * z i) < 0 := by
      rw [← hmul]; exact mul_neg_of_pos_of_neg (mul_pos hzn hprod_pos) hz_neg
    exact (mul_neg_iff.mp hneg).elim (fun h ↦ h.2.le)
      (fun h ↦ absurd h.1 (mul_pos (sq_pos_of_ne_zero hnext_nz)
        (sq_pos_of_ne_zero hprev_nz)).not_gt)
  let Fy := Finset.univ.filter fun j : Fin n ↦
    feedbackSign j * y j * y (ODE.cyclicPrev j) ≤ 0
  let Fz := Finset.univ.filter fun j : Fin n ↦
    feedbackSign j * z j * z (ODE.cyclicPrev j) ≤ 0
  have hFz_eq : Fz = insert i (insert (ODE.cyclicNext i) Fy) := by
    ext j
    simp only [Fz, Fy, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hj
      by_cases hji : j = i
      · exact Or.inl hji
      · by_cases hjn : j = ODE.cyclicNext i
        · exact Or.inr (Or.inl hjn)
        · right; right
          have hjp_ne : ODE.cyclicPrev j ≠ i := fun h ↦ hjn <| by
            have := congrArg ODE.cyclicNext h; rwa [ODE.cyclicNext_cyclicPrev] at this
          have hrel : (z j ^ 2 * z (ODE.cyclicPrev j) ^ 2) *
              (feedbackSign j * y j * y (ODE.cyclicPrev j)) =
              ((y j * z j) * (y (ODE.cyclicPrev j) * z (ODE.cyclicPrev j))) *
                (feedbackSign j * z j * z (ODE.cyclicPrev j)) := by ring
          have hsq_z : 0 < z j ^ 2 * z (ODE.cyclicPrev j) ^ 2 :=
            mul_pos (sq_pos_of_ne_zero (mem_nonZeroSet_iff.mp hz_O j))
              (sq_pos_of_ne_zero (mem_nonZeroSet_iff.mp hz_O (ODE.cyclicPrev j)))
          have hmul_le := mul_nonpos_of_nonneg_of_nonpos
            (mul_pos (hsign_agree j hji) (hsign_agree _ hjp_ne)).le hj
          rw [← hrel] at hmul_le
          rcases mul_nonpos_iff.mp hmul_le with ⟨h1, h2⟩ | ⟨h1, _⟩
          · exact h2
          · exact absurd h1 hsq_z.not_ge
    · rintro (rfl | rfl | hj)
      · exact hz_e1_pos
      · exact hz_e2_pos
      · have hji : j ≠ i := fun h ↦ hy_e1_neg (h ▸ hj)
        have hjn : j ≠ ODE.cyclicNext i := fun h ↦ hy_e2_neg (h ▸ hj)
        have hjp_ne : ODE.cyclicPrev j ≠ i := fun h ↦ hjn <| by
          have := congrArg ODE.cyclicNext h; rwa [ODE.cyclicNext_cyclicPrev] at this
        have hrel : (y j ^ 2 * y (ODE.cyclicPrev j) ^ 2) *
            (feedbackSign j * z j * z (ODE.cyclicPrev j)) =
            ((y j * z j) * (y (ODE.cyclicPrev j) * z (ODE.cyclicPrev j))) *
              (feedbackSign j * y j * y (ODE.cyclicPrev j)) := by ring
        have hsq_y : 0 < y j ^ 2 * y (ODE.cyclicPrev j) ^ 2 :=
          mul_pos (sq_pos_of_ne_zero (mem_nonZeroSet_iff.mp hy_O j))
            (sq_pos_of_ne_zero (mem_nonZeroSet_iff.mp hy_O (ODE.cyclicPrev j)))
        have hmul_le := mul_nonpos_of_nonneg_of_nonpos
          (mul_pos (hsign_agree j hji) (hsign_agree _ hjp_ne)).le hj
        rw [← hrel] at hmul_le
        rcases mul_nonpos_iff.mp hmul_le with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact h2
        · exact absurd h1 hsq_y.not_ge
  have hi_notMem : i ∉ insert (ODE.cyclicNext i) Fy := by
    simp only [Finset.mem_insert, Fy, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
    exact ⟨hne_nk.symm, hy_e1_neg⟩
  have hni_notMem : ODE.cyclicNext i ∉ Fy := by
    simp only [Fy, Finset.mem_filter, Finset.mem_univ, true_and]; exact hy_e2_neg
  change Fz.card = Fy.card + 2
  rw [hFz_eq, Finset.card_insert_of_notMem hi_notMem, Finset.card_insert_of_notMem hni_notMem]

/-- Single-zero perturbation formula (`main.tex` L785–809, with the `i = 0, n - 1` cyclic sign
erratum repaired and excluding the degenerate zero vector when `n = 1`): if `x₀ : Fin n → ℝ` has
`x₀ ≠ 0`, `x₀ i = 0`, `x₀ j ≠ 0` for all `j ≠ i`, and `x₀ ∉ Λ`, then
`sigmaMin x₀ + 2 = sigmaMax x₀`, and for any `y : Fin n → ℝ` agreeing in sign with `x₀` at
every `j ≠ i` with `y i ≠ 0`:
- `y ∈ nonZeroSet` (hence `y ∈ Λ`),
- `sigma y = sigmaMin x₀` iff `0 < feedbackSign i * y i * x₀ (cyclicPrev i)`,
- `sigma y = sigmaMax x₀` iff `feedbackSign i * y i * x₀ (cyclicPrev i) < 0`. -/
theorem single_zero_perturbation {x₀ : Fin n → ℝ} {i : Fin n}
    (hx₀_nz : x₀ ≠ 0) (hx₀_i : x₀ i = 0) (hx₀_ne : ∀ j : Fin n, j ≠ i → x₀ j ≠ 0)
    (hx₀_not : x₀ ∉ lambdaSet) :
    sigmaMin x₀ + 2 = sigmaMax x₀ ∧
    ∀ y : Fin n → ℝ, y i ≠ 0 → (∀ j : Fin n, j ≠ i → 0 < x₀ j * y j) →
      y ∈ nonZeroSet ∧
      (sigma y = sigmaMin x₀ ↔ 0 < feedbackSign i * y i * x₀ (ODE.cyclicPrev i)) ∧
      (sigma y = sigmaMax x₀ ↔ feedbackSign i * y i * x₀ (ODE.cyclicPrev i) < 0) := by
  have hi_bad : 0 ≤ feedbackSign i * feedbackSign (ODE.cyclicNext i) *
      x₀ (ODE.cyclicNext i) * x₀ (ODE.cyclicPrev i) := by
    by_contra hlt; apply hx₀_not; refine mem_lambdaSet_iff.mpr fun j hj ↦ ?_
    by_cases hji : j = i
    · subst hji; exact not_le.mp hlt
    · exact absurd hj (hx₀_ne j hji)
  have hne_pk : ODE.cyclicPrev i ≠ i := by
    intro heq
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx₀_nz
    have hji : j₀ ≠ i := fun h ↦ hj₀ (h ▸ hx₀_i)
    have hn1 : n = 1 := by
      by_contra hne1
      exact cyclicPrev_ne_self (by have := NeZero.pos n; omega) i heq
    exact hji (Fin.ext (by have := j₀.isLt; have := i.isLt; omega))
  have hne_nk : ODE.cyclicNext i ≠ i := fun h ↦ by
    have := congrArg ODE.cyclicPrev h; rw [ODE.cyclicPrev_cyclicNext] at this
    exact hne_pk this.symm
  have hprev_nz : x₀ (ODE.cyclicPrev i) ≠ 0 := hx₀_ne _ hne_pk
  have hnext_nz : x₀ (ODE.cyclicNext i) ≠ 0 := hx₀_ne _ hne_nk
  have hprod_pos : 0 < feedbackSign i * feedbackSign (ODE.cyclicNext i) *
      x₀ (ODE.cyclicNext i) * x₀ (ODE.cyclicPrev i) :=
    lt_of_le_of_ne hi_bad (mul_ne_zero (mul_ne_zero (mul_ne_zero (feedbackSign_ne_zero i)
      (feedbackSign_ne_zero _)) hnext_nz) hprev_nz).symm
  have hne_np : ODE.cyclicNext i ≠ ODE.cyclicPrev i := by
    intro h
    have hn2 : n = 2 := by
      by_contra hne2
      have h1_or_3 : n = 1 ∨ 3 ≤ n := by have := NeZero.pos n; omega
      rcases h1_or_3 with rfl | h3
      · exact hne_pk (Fin.ext (by have := (ODE.cyclicPrev i).isLt; have := i.isLt; omega))
      · exact cyclicNext_ne_cyclicPrev h3 i h
    have hsgn := feedbackSign_mul_feedbackSign_next_two hn2 i
    have hrew : feedbackSign i * feedbackSign (ODE.cyclicNext i) *
        x₀ (ODE.cyclicNext i) * x₀ (ODE.cyclicPrev i) =
        (feedbackSign i * feedbackSign (ODE.cyclicNext i)) * x₀ (ODE.cyclicPrev i) ^ 2 := by
      rw [h]; ring
    rw [hrew, hsgn] at hprod_pos
    nlinarith [sq_pos_of_ne_zero hprev_nz]
  let yPos : Fin n → ℝ := fun j ↦
    if j = i then feedbackSign i * x₀ (ODE.cyclicPrev i) else x₀ j
  let yNeg : Fin n → ℝ := fun j ↦
    if j = i then -(feedbackSign i * x₀ (ODE.cyclicPrev i)) else x₀ j
  have hy_nz : ∀ y : Fin n → ℝ, y i ≠ 0 → (∀ j, j ≠ i → 0 < x₀ j * y j) → y ∈ nonZeroSet := by
    intro y hyi hy_ag
    refine mem_nonZeroSet_iff.mpr fun j ↦ ?_
    by_cases hji : j = i
    · subst hji; exact hyi
    · intro hyj; have hp := hy_ag j hji; rw [hyj, mul_zero] at hp; exact lt_irrefl _ hp
  have hy_pres : ∀ y : Fin n → ℝ, (∀ j, j ≠ i → 0 < x₀ j * y j) →
      PreservesNonzeroSigns x₀ y := fun y hy_ag ↦
    preservesNonzeroSigns_iff.mpr fun j hj ↦ hy_ag j (fun h ↦ hj (h ▸ hx₀_i))
  have hyPos_O : yPos ∈ nonZeroSet := hy_nz yPos (by
    dsimp [yPos]; simp [mul_ne_zero (feedbackSign_ne_zero i) hprev_nz]) (fun j hj ↦ by
    dsimp [yPos]; simp only [hj, ↓reduceIte]; exact mul_self_pos.mpr (hx₀_ne j hj))
  have hyNeg_O : yNeg ∈ nonZeroSet := hy_nz yNeg (by
    dsimp [yNeg]; simp [neg_ne_zero.mpr (mul_ne_zero (feedbackSign_ne_zero i) hprev_nz)])
    (fun j hj ↦ by dsimp [yNeg]; simp only [hj, ↓reduceIte]; exact mul_self_pos.mpr (hx₀_ne j hj))
  have hyPos_pres : PreservesNonzeroSigns x₀ yPos := hy_pres yPos fun j hj ↦ by
    dsimp [yPos]; simp only [hj, ↓reduceIte]; exact mul_self_pos.mpr (hx₀_ne j hj)
  have hyNeg_pres : PreservesNonzeroSigns x₀ yNeg := hy_pres yNeg fun j hj ↦ by
    dsimp [yNeg]; simp only [hj, ↓reduceIte]; exact mul_self_pos.mpr (hx₀_ne j hj)
  have hyPos_cond : 0 < feedbackSign i * yPos i * x₀ (ODE.cyclicPrev i) := by
    have hval : yPos i = feedbackSign i * x₀ (ODE.cyclicPrev i) := by dsimp [yPos]; simp
    rw [hval, feedbackSign_mul_self_sq_eq]; exact sq_pos_of_ne_zero hprev_nz
  have hyNeg_cond : feedbackSign i * yNeg i * x₀ (ODE.cyclicPrev i) < 0 := by
    have hval : yNeg i = -(feedbackSign i * x₀ (ODE.cyclicPrev i)) := by dsimp [yNeg]; simp
    rw [hval, mul_neg, neg_mul, feedbackSign_mul_self_sq_eq]
    exact neg_lt_zero.mpr (sq_pos_of_ne_zero hprev_nz)
  have hyNeg_eq : sigma yNeg = sigma yPos + 2 :=
    single_zero_sigma_diff hx₀_ne hne_nk hprev_nz hnext_nz hprod_pos
      hyPos_O hyNeg_O hyPos_pres hyNeg_pres hyPos_cond hyNeg_cond
  have hmin_eq_yPos : sigmaMin x₀ = sigma yPos := by
    have hle := sigmaMin_le_sigma_of_preservesNonzeroSigns hyPos_O hyPos_pres
    have hge : sigma yPos ≤ sigmaMin x₀ := by
      rw [sigmaMin_eq_sInf_preservesNonzeroSigns]
      refine le_csInf ⟨sigma yPos, yPos, ⟨hyPos_O, hyPos_pres⟩, rfl⟩ ?_
      rintro _ ⟨z, ⟨hz_O, hz_pres⟩, rfl⟩; dsimp only
      rcases lt_trichotomy (feedbackSign i * z i * x₀ (ODE.cyclicPrev i)) 0 with hlt | heq | hgt
      · have hz_eq := single_zero_sigma_diff hx₀_ne hne_nk hprev_nz hnext_nz hprod_pos
          hyPos_O hz_O hyPos_pres hz_pres hyPos_cond hlt
        omega
      · exact absurd heq
          (mul_ne_zero (mul_ne_zero (feedbackSign_ne_zero i) (mem_nonZeroSet_iff.mp hz_O i))
            hprev_nz)
      · have hz_eq := single_zero_sigma_diff hx₀_ne hne_nk hprev_nz hnext_nz hprod_pos
          hz_O hyNeg_O hz_pres hyNeg_pres hgt hyNeg_cond
        omega
    omega
  have hmax_eq_yNeg : sigmaMax x₀ = sigma yNeg := by
    have hle := sigma_le_sigmaMax_of_preservesNonzeroSigns hyNeg_O hyNeg_pres
    have hge : sigmaMax x₀ ≤ sigma yNeg := by
      rw [sigmaMax_eq_sSup_preservesNonzeroSigns]
      refine csSup_le ⟨sigma yNeg, yNeg, ⟨hyNeg_O, hyNeg_pres⟩, rfl⟩ ?_
      rintro _ ⟨z, ⟨hz_O, hz_pres⟩, rfl⟩; dsimp only
      rcases lt_trichotomy (feedbackSign i * z i * x₀ (ODE.cyclicPrev i)) 0 with hlt | heq | hgt
      · have hz_eq := single_zero_sigma_diff hx₀_ne hne_nk hprev_nz hnext_nz hprod_pos
          hyPos_O hz_O hyPos_pres hz_pres hyPos_cond hlt
        omega
      · exact absurd heq
          (mul_ne_zero (mul_ne_zero (feedbackSign_ne_zero i) (mem_nonZeroSet_iff.mp hz_O i))
            hprev_nz)
      · have hz_eq := single_zero_sigma_diff hx₀_ne hne_nk hprev_nz hnext_nz hprod_pos
          hz_O hyNeg_O hz_pres hyNeg_pres hgt hyNeg_cond
        omega
    omega
  refine ⟨by omega, fun y hyi hy_ag ↦ ?_⟩
  have hyO : y ∈ nonZeroSet := hy_nz y hyi hy_ag
  have hyP : PreservesNonzeroSigns x₀ y := hy_pres y hy_ag
  have hne0 : feedbackSign i * y i * x₀ (ODE.cyclicPrev i) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (feedbackSign_ne_zero i) hyi) hprev_nz
  refine ⟨hyO, ?_, ?_⟩
  · constructor
    · intro hsig; by_contra hle
      have hlt : feedbackSign i * y i * x₀ (ODE.cyclicPrev i) < 0 :=
        lt_of_le_of_ne (not_lt.mp hle) hne0
      have h2 := single_zero_sigma_diff hx₀_ne hne_nk hprev_nz hnext_nz hprod_pos
        hyPos_O hyO hyPos_pres hyP hyPos_cond hlt
      omega
    · intro hpos
      have h2 := single_zero_sigma_diff hx₀_ne hne_nk hprev_nz hnext_nz hprod_pos
        hyO hyNeg_O hyP hyNeg_pres hpos hyNeg_cond
      omega
  · constructor
    · intro hsig; by_contra hge
      have hpos : 0 < feedbackSign i * y i * x₀ (ODE.cyclicPrev i) :=
        lt_of_le_of_ne (not_lt.mp hge) hne0.symm
      have h2 := single_zero_sigma_diff hx₀_ne hne_nk hprev_nz hnext_nz hprod_pos
        hyO hyNeg_O hyP hyNeg_pres hpos hyNeg_cond
      omega
    · intro hneg
      have h2 := single_zero_sigma_diff hx₀_ne hne_nk hprev_nz hnext_nz hprod_pos
        hyPos_O hyO hyPos_pres hyP hyPos_cond hneg
      omega

end SingleZeroPerturbation

end Papers.arxiv_2401_08137
