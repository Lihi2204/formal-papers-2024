module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Bhowmick, "A problem of
   Erd\H{o}s about rich distances", arXiv:2407.01174, https://arxiv.org/abs/2407.01174v3. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_01174.ReflectionChain
public import Papers.arxiv_2407_01174.TheoremOne

/-!
# Generalized Rich Distance Configurations and Collision-Avoiding Rotations

Formalization of the generalized rich-distance theorem from
Bhowmick (`arXiv:2407.01174v3`, Sections 1 and 3), combining non-overlapping reflection chains of
regular `(k + 2)`-gons (`ReflectionChain.lean`) with collision-avoiding rotations around a shared
vertex, together with the explicit 8-point configuration from Figure 4 (`m = 3, n = 8`) and
formal counterexamples at `m = 0`. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_01174.rotateAround`, `Papers.arxiv_2407_01174.isometry_rotateAround`,
  `Papers.arxiv_2407_01174.rotateAround_self`,
  `Papers.arxiv_2407_01174.injOn_Ioo_rotateAround`: planar rotation around `v₀` and angle
  injectivity on `(0, 2π)` for `w ≠ v₀`.
* `Papers.arxiv_2407_01174.exists_disjoint_rotation`,
  `Papers.arxiv_2407_01174.exists_rotated_extension`: collision-avoiding rotation selection and
  iterated vertex-sharing extensions.
* `Papers.arxiv_2407_01174.card_biUnion_range_of_inter_eq_two`,
  `Papers.arxiv_2407_01174.rich_distance_decomp`: reflection-chain union cardinality and
  Euclidean division bounds `n = (m + 1) * k + r` (`2 ≤ r ≤ m + 2`).
* `Papers.arxiv_2407_01174.theorem_rich_distance_generalized`,
  `Papers.arxiv_2407_01174.theorem_rich_distance_generalized_card_eq`,
  `Papers.arxiv_2407_01174.theorem_rich_distance_of_generalized`: generalized rich-distance
  theorem for `1 ≤ m` and specialization at `m = 1`.
* `Papers.arxiv_2407_01174.figureFourSet`,
  `Papers.arxiv_2407_01174.figure_four_eight_points`: explicit 8-point witness (`m = 3, n = 8`).
* `Papers.arxiv_2407_01174.not_rich_distance_generalized_zero_two`,
  `Papers.arxiv_2407_01174.not_rich_distance_generalized_zero_even`: counterexamples at `m = 0`
  for every positive even `n = 2 * q`.

## Source correspondence

* Bhowmick, *A problem of Erd\H{o}s about rich distances*, `arXiv:2407.01174v3`
  (`main.tex`), Section 1 and
  Section 3 (Figure 4, `main.tex:327-367`, and proof, `main.tex:369-374`).

## Formalization Notes

* In `arXiv:2407.01174v3` (`\label{thm:richdistance2}`, `main.tex:171-173`), the parameter `m`
  is left unquantified in the displayed theorem statement. At `m = 0`, requiring `⌊n / 2⌋`
  distinct distances to each occur at least `n` times fails for every positive even `n = 2 * q`
  (`1 ≤ q`), since `q * (2 * q) > (2 * q).choose 2 = q * (2 * q - 1)`
  (`not_rich_distance_generalized_zero_two`, `not_rich_distance_generalized_zero_even`), and the
  floor step `⌊(k + 1) / 2⌋ ≥ ⌊n / (2 * (m + 1))⌋` (`main.tex:373`) also fails at `m = 0, k = 2,
  r = 2, n = 4`. `theorem_rich_distance_generalized` states the explicit domain hypothesis
  `1 ≤ m`, under which the theorem holds for all `n : ℕ`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2407_01174

section PlanarRotations

private lemma toLp2_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by ext i; fin_cases i <;> [exact h0; exact h1]

/-- Counterclockwise planar rotation of `x` by angle `θ` around `v₀` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rotateAround (v₀ : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![v₀ 0 + Real.cos θ * (x 0 - v₀ 0) - Real.sin θ * (x 1 - v₀ 1),
      v₀ 1 + Real.sin θ * (x 0 - v₀ 0) + Real.cos θ * (x 1 - v₀ 1)]

/-- Definitional expansion of `rotateAround`. -/
theorem rotateAround_def (v₀ : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    rotateAround v₀ θ = fun x ↦ WithLp.toLp 2
      ![v₀ 0 + Real.cos θ * (x 0 - v₀ 0) - Real.sin θ * (x 1 - v₀ 1),
        v₀ 1 + Real.sin θ * (x 0 - v₀ 0) + Real.cos θ * (x 1 - v₀ 1)] := by rfl

/-- Coordinate evaluation of `rotateAround`. -/
@[simp, grind =]
theorem rotateAround_apply (v₀ : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    rotateAround v₀ θ x i =
      if i = 0 then v₀ 0 + Real.cos θ * (x 0 - v₀ 0) - Real.sin θ * (x 1 - v₀ 1)
      else v₀ 1 + Real.sin θ * (x 0 - v₀ 0) + Real.cos θ * (x 1 - v₀ 1) := by
  rw [rotateAround_def]; fin_cases i <;> simp

/-- Rotation around `v₀` fixes `v₀` for every angle `θ`. -/
@[simp, grind =]
theorem rotateAround_self (v₀ : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    rotateAround v₀ θ v₀ = v₀ :=
  toLp2_ext (by simp) (by simp)

/-- Planar rotation around `v₀` by angle `θ` is an isometry of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isometry_rotateAround (v₀ : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    Isometry (rotateAround v₀ θ) := by
  refine Isometry.of_dist_eq fun x y ↦ (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, rotateAround_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  linear_combination ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) * Real.sin_sq_add_cos_sq θ

private lemma eq_of_cos_eq_and_sin_eq_on_Ioo {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ Set.Ioo 0 (2 * Real.pi)) (h₂ : θ₂ ∈ Set.Ioo 0 (2 * Real.pi))
    (hc : Real.cos θ₁ = Real.cos θ₂) (hs : Real.sin θ₁ = Real.sin θ₂) :
    θ₁ = θ₂ := by
  by_contra hne
  have hcos_sub : Real.cos (θ₁ - θ₂) = 1 := by
    rw [Real.cos_sub, hc, hs]; linear_combination Real.cos_sq_add_sin_sq θ₂
  set δ : ℝ := if θ₁ ≤ θ₂ then θ₂ - θ₁ else θ₁ - θ₂
  have hδ_pos : 0 < δ := by
    dsimp [δ]; split_ifs with hle
    · exact sub_pos.mpr (lt_of_le_of_ne hle hne)
    · exact sub_pos.mpr (lt_of_not_ge hle)
  have hδ_lt : δ < 2 * Real.pi := by dsimp [δ]; split_ifs <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  have hcos_δ : Real.cos δ = 1 := by
    dsimp [δ]; split_ifs
    · rw [← Real.cos_neg, neg_sub]; exact hcos_sub
    · exact hcos_sub
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  rcases le_or_gt δ Real.pi with hpi | hpi
  · have hlt := Real.strictAntiOn_cos h0_mem ⟨hδ_pos.le, hpi⟩ hδ_pos
    rw [Real.cos_zero, hcos_δ] at hlt; exact lt_irrefl 1 hlt
  · have hlt := Real.strictAntiOn_cos h0_mem ⟨by linarith, by linarith⟩
      (sub_pos.mpr hδ_lt : 0 < 2 * Real.pi - δ)
    rw [Real.cos_zero, Real.cos_two_pi_sub, hcos_δ] at hlt; exact lt_irrefl 1 hlt

/-- For any point `w ≠ v₀`, the rotation orbit `θ ↦ rotateAround v₀ θ w` is injective on
`Set.Ioo 0 (2 * Real.pi)`. -/
theorem injOn_Ioo_rotateAround {v₀ w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ v₀) :
    Set.InjOn (fun θ ↦ rotateAround v₀ θ w) (Set.Ioo 0 (2 * Real.pi)) := by
  intro θ₁ h₁ θ₂ h₂ heq
  set a : ℝ := w 0 - v₀ 0
  set b : ℝ := w 1 - v₀ 1
  have hab_ne : a ^ 2 + b ^ 2 ≠ 0 := fun hzero ↦ hw (toLp2_ext
    (sub_eq_zero.mp (by nlinarith [sq_nonneg a, sq_nonneg b]))
    (sub_eq_zero.mp (by nlinarith [sq_nonneg a, sq_nonneg b])))
  have h0 := congrArg (· 0) heq; have h1 := congrArg (· 1) heq
  simp only [rotateAround_apply, Fin.isValue, ↓reduceIte, one_ne_zero] at h0 h1
  have h0' : (Real.cos θ₁ - Real.cos θ₂) * a - (Real.sin θ₁ - Real.sin θ₂) * b = 0 := by
    dsimp [a, b]; linarith
  have h1' : (Real.sin θ₁ - Real.sin θ₂) * a + (Real.cos θ₁ - Real.cos θ₂) * b = 0 := by
    dsimp [a, b]; linarith
  have hc_mul : (Real.cos θ₁ - Real.cos θ₂) * (a ^ 2 + b ^ 2) = 0 := by
    linear_combination a * h0' + b * h1'
  have hs_mul : (Real.sin θ₁ - Real.sin θ₂) * (a ^ 2 + b ^ 2) = 0 := by
    linear_combination a * h1' - b * h0'
  exact eq_of_cos_eq_and_sin_eq_on_Ioo h₁ h₂
    (sub_eq_zero.mp ((mul_eq_zero.mp hc_mul).resolve_right hab_ne))
    (sub_eq_zero.mp ((mul_eq_zero.mp hs_mul).resolve_right hab_ne))

/-- Given finite planar sets `P₀` and `B` both containing `v₀`, there exists a rotation angle
`θ ∈ Set.Ioo 0 (2 * Real.pi)` around `v₀` such that `Q := P₀.image (rotateAround v₀ θ)` satisfies
`Q ∩ B = {v₀}`, `(Q ∪ B).card = B.card + (P₀.card - 1)`, and additive distance multiplicity for
every distance `d`. -/
theorem exists_disjoint_rotation {P₀ B : Finset (EuclideanSpace ℝ (Fin 2))}
    {v₀ : EuclideanSpace ℝ (Fin 2)} (hvP : v₀ ∈ P₀) (hvB : v₀ ∈ B) :
    ∃ θ ∈ Set.Ioo 0 (2 * Real.pi),
      let Q := P₀.image (rotateAround v₀ θ)
      Q ∩ B = {v₀} ∧
        (Q ∪ B).card = B.card + (P₀.card - 1) ∧
        ∀ d : ℝ, distMultiplicity B d + distMultiplicity P₀ d ≤ distMultiplicity (Q ∪ B) d := by
  classical
  let K := P₀.erase v₀ ×ˢ B
  let N := K.card
  let M := Finset.range (N + 1)
  let ang : ℕ → ℝ := fun j ↦ ((j + 1 : ℕ) : ℝ) * Real.pi / ((N + 2 : ℕ) : ℝ)
  have hN2_pos : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
  have hang_mem : ∀ j ∈ M, ang j ∈ Set.Ioo 0 (2 * Real.pi) := by
    intro j hj
    have hj_lt : j < N + 1 := Finset.mem_range.mp hj
    have hj_le : ((j + 1 : ℕ) : ℝ) < ((N + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : j + 1 < N + 2)
    refine ⟨div_pos (mul_pos (by positivity) Real.pi_pos) hN2_pos, ?_⟩
    have hlt_pi : ang j < Real.pi := by
      dsimp [ang]; rw [div_lt_iff₀ hN2_pos]; nlinarith [Real.pi_pos]
    linarith [Real.pi_pos]
  have hang_inj : Function.Injective ang := by
    intro i j hij
    have hmul : ((i + 1 : ℕ) : ℝ) * Real.pi = ((j + 1 : ℕ) : ℝ) * Real.pi :=
      (div_left_inj₀ hN2_pos.ne').mp hij
    have hnat : i + 1 = j + 1 := by
      exact_mod_cast mul_right_cancel₀ Real.pi_pos.ne' hmul
    omega
  let badIdx : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → Finset ℕ :=
    fun p ↦ M.filter fun j ↦ rotateAround v₀ (ang j) p.1 = p.2
  have hbad_le : ∀ p ∈ K, (badIdx p).card ≤ 1 := by
    intro p hp
    have hw_ne : p.1 ≠ v₀ := (Finset.mem_erase.mp (Finset.mem_product.mp hp).1).1
    refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
    rcases Finset.mem_filter.mp hi with ⟨hiM, hi_eq⟩
    rcases Finset.mem_filter.mp hj with ⟨hjM, hj_eq⟩
    exact hang_inj (injOn_Ioo_rotateAround hw_ne (hang_mem i hiM) (hang_mem j hjM)
      (hi_eq.trans hj_eq.symm))
  let badAll := K.biUnion badIdx
  have hbadAll_card : badAll.card ≤ N :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_sum hbad_le).trans (by simp [N]))
  have hex_good : ∃ j ∈ M, j ∉ badAll := by
    by_contra hall; push Not at hall
    have := Finset.card_le_card hall
    have : M.card = N + 1 := Finset.card_range (N + 1)
    omega
  obtain ⟨j, hjM, hj_not_bad⟩ := hex_good
  refine ⟨ang j, hang_mem j hjM, ?_⟩
  dsimp only
  set θ : ℝ := ang j
  set Q := P₀.image (rotateAround v₀ θ)
  have hinter_eq : Q ∩ B = {v₀} := by
    ext y; rw [Finset.mem_inter, Finset.mem_singleton]
    refine ⟨fun ⟨hyQ, hyB⟩ ↦ ?_, fun hy ↦ ?_⟩
    · obtain ⟨w, hwP, rfl⟩ := Finset.mem_image.mp hyQ
      by_cases hwv : w = v₀
      · rw [hwv, rotateAround_self]
      · exact False.elim (hj_not_bad (Finset.mem_biUnion.mpr ⟨(w, rotateAround v₀ θ w),
          Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hwv, hwP⟩, hyB⟩,
          Finset.mem_filter.mpr ⟨hjM, rfl⟩⟩))
    · rw [hy]; exact ⟨Finset.mem_image.mpr ⟨v₀, hvP, rotateAround_self v₀ θ⟩, hvB⟩
  have hQ_card : Q.card = P₀.card :=
    Finset.card_image_of_injective _ (isometry_rotateAround v₀ θ).injective
  have hP_pos : 1 ≤ P₀.card := Finset.one_le_card.mpr ⟨v₀, hvP⟩
  have hinter_card : (Q ∩ B).card = 1 := by rw [hinter_eq, Finset.card_singleton]
  have hunion_card : (Q ∪ B).card = B.card + (P₀.card - 1) := by
    have := Finset.card_union_add_card_inter Q B; omega
  refine ⟨hinter_eq, hunion_card, fun d ↦ ?_⟩
  have hmultQ : distMultiplicity Q d = distMultiplicity P₀ d :=
    distMultiplicity_image_isometry (isometry_rotateAround v₀ θ) d
  have hle := distMultiplicity_union_ge_of_inter_card_le_one (le_of_eq hinter_card) d
  omega

/-- Iteratively adjoining `t` collision-avoiding rotations of `P₀` (`P₀.card = k + 2`) around
`v₀ ∈ P₀ ∩ S₀` yields a point set `S` of cardinality `S₀.card + t * (k + 1)` with distance
multiplicity at least `distMultiplicity S₀ d + t * distMultiplicity P₀ d` for every `d`. -/
theorem exists_rotated_extension {P₀ S₀ : Finset (EuclideanSpace ℝ (Fin 2))}
    {v₀ : EuclideanSpace ℝ (Fin 2)} {k : ℕ} (hvP : v₀ ∈ P₀) (hvS : v₀ ∈ S₀)
    (hPcard : P₀.card = k + 2) (t : ℕ) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin 2)),
      v₀ ∈ S ∧ S.card = S₀.card + t * (k + 1) ∧
        ∀ d : ℝ, distMultiplicity S₀ d + t * distMultiplicity P₀ d ≤ distMultiplicity S d := by
  classical
  induction t with
  | zero => exact ⟨S₀, hvS, by simp, fun d ↦ by simp⟩
  | succ t ih =>
    obtain ⟨B, hvB, hBcard, hBmult⟩ := ih
    obtain ⟨θ, -, hrot⟩ := exists_disjoint_rotation hvP hvB
    rcases hrot with ⟨_, hcard_union, hmult_union⟩
    let Q := P₀.image (rotateAround v₀ θ)
    refine ⟨Q ∪ B, Finset.mem_union_right Q hvB, ?_, fun d ↦ ?_⟩
    · have hcard' : (Q ∪ B).card = B.card + (P₀.card - 1) := hcard_union
      rw [hcard', hBcard, hPcard, show k + 2 - 1 = k + 1 by omega]; ring
    · have hm1 := hBmult d
      have hm2 : distMultiplicity B d + distMultiplicity P₀ d ≤ distMultiplicity (Q ∪ B) d :=
        hmult_union d
      have hmul : (t + 1) * distMultiplicity P₀ d =
          t * distMultiplicity P₀ d + distMultiplicity P₀ d := by ring
      omega

end PlanarRotations

section ChainCardinalityAndArithmetic

/-- If `P 0, ..., P s` each have cardinality `p` (`2 ≤ p`) and each `P j` (`1 ≤ j ≤ s`) shares
exactly `2` points with `(Finset.range j).biUnion P`, then their union has cardinality
`p + s * (p - 2)`. -/
theorem card_biUnion_range_of_inter_eq_two {α : Type*} [DecidableEq α] (P : ℕ → Finset α)
    {p s : ℕ} (hp : 2 ≤ p) (hcard : ∀ j ≤ s, (P j).card = p)
    (hinter : ∀ j : ℕ, 1 ≤ j → j ≤ s → (P j ∩ (Finset.range j).biUnion P).card = 2) :
    ((Finset.range (s + 1)).biUnion P).card = p + s * (p - 2) := by
  induction s with
  | zero => simpa using hcard 0 le_rfl
  | succ s ih =>
    have ih' := ih (fun j hj ↦ hcard j (Nat.le_succ_of_le hj))
      (fun j hj1 hjs ↦ hinter j hj1 (Nat.le_succ_of_le hjs))
    rw [Finset.range_add_one, Finset.biUnion_insert]
    have hunion := Finset.card_union_add_card_inter (P (s + 1)) ((Finset.range (s + 1)).biUnion P)
    have hPs := hcard (s + 1) le_rfl
    have hIs := hinter (s + 1) (Nat.succ_le_succ (Nat.zero_le s)) le_rfl
    have hstep : (s + 1) * (p - 2) = s * (p - 2) + (p - 2) := by ring
    omega

/-- Euclidean division decomposition `n = (m + 1) * k + r` with `1 ≤ k`, `2 ≤ r ≤ m + 2`, and
`n / (2 * (m + 1)) ≤ (k + 1) / 2` whenever `1 ≤ m` and `m + 3 ≤ n`. -/
theorem rich_distance_decomp {m n : ℕ} (hm : 1 ≤ m) (hn : m + 3 ≤ n) :
    let k := (n - 2) / (m + 1)
    let r := (n - 2) % (m + 1) + 2
    1 ≤ k ∧ 2 ≤ r ∧ r ≤ m + 2 ∧ (m + 1) * k + r = n ∧ n / (2 * (m + 1)) ≤ (k + 1) / 2 := by
  dsimp only
  set k := (n - 2) / (m + 1)
  set r := (n - 2) % (m + 1) + 2
  have hm1_pos : 0 < m + 1 := by omega
  have hk1 : 1 ≤ k := (Nat.le_div_iff_mul_le hm1_pos).mpr (by omega)
  have hmod_lt : (n - 2) % (m + 1) < m + 1 := Nat.mod_lt (n - 2) hm1_pos
  have hr_hi : r ≤ m + 2 := by omega
  have hdiv_mod : (m + 1) * k + (n - 2) % (m + 1) = n - 2 := Nat.div_add_mod (n - 2) (m + 1)
  have hsum : (m + 1) * k + r = n := by omega
  have hfloor : n / (2 * (m + 1)) ≤ (k + 1) / 2 := by
    suffices hlt : n / (2 * (m + 1)) < (k + 1) / 2 + 1 by omega
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * (m + 1))]
    rcases Nat.even_or_odd' k with ⟨u, hku | hku⟩
    · rw [show (k + 1) / 2 = u by omega]; nlinarith
    · rw [show (k + 1) / 2 = u + 1 by omega]; nlinarith
  exact ⟨hk1, by omega, hr_hi, hsum, hfloor⟩

end ChainCardinalityAndArithmetic

section GeneralizedRichDistanceTheorem

/-- For every `1 ≤ m` and `n : ℕ`, there exists an `n`-point set in the Euclidean plane in which
at least `n / (2 * (m + 1))` distinct distances each occur at least `n + m` times. -/
theorem theorem_rich_distance_generalized {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin 2)),
      S.card = n ∧ HasRichDistances S (n / (2 * (m + 1))) (n + m) := by
  classical
  by_cases hn : n < m + 3
  · refine ⟨linePoints n, card_linePoints n, ?_⟩
    rw [Nat.div_eq_of_lt (by omega : n < 2 * (m + 1))]
    exact hasRichDistances_zero_left _ _
  · rcases rich_distance_decomp hm (Nat.le_of_not_lt hn) with ⟨hk1, hr_lo, hr_hi, hsum, hfloor⟩
    set k := (n - 2) / (m + 1)
    set r := (n - 2) % (m + 1) + 2
    set p := k + 2
    set s := m + 2 - r
    set t := r - 2
    have hp3 : 3 ≤ p := by omega
    obtain ⟨P, v₀, hv₀, hiso, hinter⟩ := exists_reflection_polygon_chain hp3 s
    let S₀ := (Finset.range (s + 1)).biUnion P
    have hvS₀ : v₀ ∈ S₀ := Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (by omega), hv₀⟩
    have hPcard_all : ∀ j : ℕ, (P j).card = p := fun j ↦ by
      obtain ⟨f, hf, hPj⟩ := hiso j
      rw [hPj, ← regularPolygonFinset_def, Finset.card_image_of_injective _ hf.injective,
        card_regularPolygonFinset hp3 0 one_pos 0]
    have hS₀_card : S₀.card = p + s * (p - 2) :=
      card_biUnion_range_of_inter_eq_two P (by omega) (fun j _ ↦ hPcard_all j) hinter
    obtain ⟨S, -, hScard, hSmult⟩ := exists_rotated_extension hv₀ hvS₀ (hPcard_all 0) t
    have hScard_eq : S.card = n := by
      rw [hScard, hS₀_card, show p - 2 = k by omega,
        show p + s * k + t * (k + 1) = (s + t + 1) * k + (t + 2) by dsimp [p]; ring,
        show s + t + 1 = m + 1 by omega, show t + 2 = r by omega, hsum]
    refine ⟨S, hScard_eq, ?_⟩
    let D := regularPolygonDistances p 1
    have hDcard : D.card = (k + 1) / 2 := by
      simpa [D, p] using card_regularPolygonDistances hp3 one_pos
    refine hasRichDistances_iff.mpr ⟨D, hfloor.trans hDcard.ge, fun d hd ↦ ?_⟩
    obtain ⟨idx, hidx1, hidx2, rfl⟩ := mem_regularPolygonDistances_iff.mp hd
    have hPmult : ∀ j : ℕ, distMultiplicity (P j) (regularStepDist p 1 idx) = p := fun j ↦ by
      obtain ⟨f, hf, hPj⟩ := hiso j
      rw [hPj, ← regularPolygonFinset_def, distMultiplicity_image_isometry hf,
        distMultiplicity_regularPolygonFinset hp3 0 one_pos 0 hidx1 hidx2]
    have hS₀_mult : (s + 1) * p - s ≤ distMultiplicity S₀ (regularStepDist p 1 idx) :=
      distMultiplicity_biUnion_ge_of_inter_card_le_two P (by omega : 1 ≤ p)
        (regularStepDist p 1 idx) (fun j _ ↦ (hPmult j).ge)
        (fun j hj1 hjs ↦ (hinter j hj1 hjs).le)
    have hstep := hSmult (regularStepDist p 1 idx)
    rw [hPmult 0] at hstep
    have hsub_le : s ≤ (s + 1) * p := by nlinarith
    have h1 : (s + 1) * p + t * p = (m + 1) * k + 2 * m + 2 := by
      calc
        (s + 1) * p + t * p = (s + 1 + t) * p := by ring
        _ = (m + 1) * p := by rw [show s + 1 + t = m + 1 by omega]
        _ = (m + 1) * k + 2 * m + 2 := by dsimp [p]; ring
    omega

/-- Exact-cardinality formulation of the generalized rich-distance theorem: for every `1 ≤ m`
and `n : ℕ`, there exist an `n`-point planar set `S` and a finset `D` of `n / (2 * (m + 1))`
distinct distances each occurring with multiplicity at least `n + m`. -/
theorem theorem_rich_distance_generalized_card_eq {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = n ∧
      ∃ D : Finset ℝ, D.card = n / (2 * (m + 1)) ∧ ∀ d ∈ D, n + m ≤ distMultiplicity S d := by
  obtain ⟨S, hcard, hrich⟩ := theorem_rich_distance_generalized hm n
  exact ⟨S, hcard, hasRichDistances_iff_card_eq.mp hrich⟩

/-- Specializing `theorem_rich_distance_generalized` to `m = 1` directly recovers the `n / 4`
and `n + 1` bound for all `n : ℕ`. -/
theorem theorem_rich_distance_of_generalized (n : ℕ) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin 2)),
      S.card = n ∧ HasRichDistances S (n / 4) (n + 1) := by
  simpa using theorem_rich_distance_generalized le_rfl n

end GeneralizedRichDistanceTheorem

section FigureFourAndCounterexamples

/-- Outer vertex `(0, 2√3)` obtained by reflecting `(0, 0)` across the horizontal edge connecting
`(1, √3)` and `(-1, √3)` of the radius-`2` regular hexagon centered at the origin. -/
noncomputable def figureFourReflectedPt : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, 2 * Real.sqrt 3]

/-- Definitional expansion of `figureFourReflectedPt`. -/
theorem figureFourReflectedPt_def :
    figureFourReflectedPt = WithLp.toLp 2 ![0, 2 * Real.sqrt 3] := by rfl

/-- Coordinate evaluation of `figureFourReflectedPt`. -/
@[simp, grind =]
theorem figureFourReflectedPt_apply (i : Fin 2) :
    figureFourReflectedPt i = if i = 0 then 0 else 2 * Real.sqrt 3 := by
  rw [figureFourReflectedPt_def]; fin_cases i <;> simp

/-- Explicit 8-point planar configuration for `m = 3, n = 8`, formed by the origin `(0, 0)`,
the six vertices of `regularPolygonFinset 6 0 2 0` (three equilateral triangles of side `2`
sharing `(0, 0)`), and the reflected vertex `figureFourReflectedPt`. -/
noncomputable def figureFourSet : Finset (EuclideanSpace ℝ (Fin 2)) :=
  insert 0 (insert figureFourReflectedPt (regularPolygonFinset 6 0 2 0))

/-- Definitional expansion of `figureFourSet`. -/
theorem figureFourSet_def :
    figureFourSet =
      insert 0 (insert figureFourReflectedPt (regularPolygonFinset 6 0 2 0)) := by rfl

private lemma hex_vertex_one_eq :
    Polygon.regular 6 0 2 0 1 = WithLp.toLp 2 ![1, Real.sqrt 3] := by
  have hc : Real.cos (2 * Real.pi / 6) = 1 / 2 := by
    rw [show (2 * Real.pi / 6 : ℝ) = Real.pi / 3 by ring, Real.cos_pi_div_three]
  have hs : Real.sin (2 * Real.pi / 6) = Real.sqrt 3 / 2 := by
    rw [show (2 * Real.pi / 6 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three]
  refine toLp2_ext ?_ ?_
  · simp only [Polygon.regular_apply, PiLp.zero_apply, Fin.isValue, ↓reduceIte, zero_add,
      Fin.val_one, Nat.cast_one, mul_one, Nat.cast_ofNat, Matrix.cons_val_zero, hc]; norm_num
  · simp only [Polygon.regular_apply, PiLp.zero_apply, Fin.isValue, one_ne_zero, ↓reduceIte,
      zero_add, Fin.val_one, Nat.cast_one, mul_one, Nat.cast_ofNat, Matrix.cons_val_one,
      Matrix.cons_val_zero, hs]; ring

private lemma hex_vertex_two_eq :
    Polygon.regular 6 0 2 0 2 = WithLp.toLp 2 ![-1, Real.sqrt 3] := by
  have hc : Real.cos (2 * Real.pi * 2 / 6) = -(1 / 2) := by
    rw [show (2 * Real.pi * 2 / 6 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have hs : Real.sin (2 * Real.pi * 2 / 6) = Real.sqrt 3 / 2 := by
    rw [show (2 * Real.pi * 2 / 6 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  refine toLp2_ext ?_ ?_
  · simp only [Polygon.regular_apply, PiLp.zero_apply, Fin.isValue, ↓reduceIte, zero_add,
      Fin.val_two, Nat.cast_ofNat, Matrix.cons_val_zero, hc]; norm_num
  · simp only [Polygon.regular_apply, PiLp.zero_apply, Fin.isValue, one_ne_zero, ↓reduceIte,
      zero_add, Fin.val_two, Nat.cast_ofNat, Matrix.cons_val_one, Matrix.cons_val_zero, hs]; ring

/-- `figureFourReflectedPt` is the point reflection of `(0, 0)` across the midpoint of vertices
`1` and `2` of `Polygon.regular 6 0 2 0`. -/
theorem figureFourReflectedPt_eq_reflPt :
    reflPt ((2⁻¹ : ℝ) • (Polygon.regular 6 0 2 0 1 + Polygon.regular 6 0 2 0 2)) 0 =
      figureFourReflectedPt := by
  rw [reflPt_apply, hex_vertex_one_eq, hex_vertex_two_eq]
  refine toLp2_ext ?_ ?_
  · simp
  · simp; ring

private lemma dist_zero_of_mem_hex {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ regularPolygonFinset 6 0 2 0) : dist x 0 = 2 := by
  obtain ⟨i, rfl⟩ := mem_regularPolygonFinset_iff.mp hx
  exact Polygon.dist_regular_center 6 0 (by norm_num) 0 i

private lemma zero_notMem_hex : (0 : EuclideanSpace ℝ (Fin 2)) ∉ regularPolygonFinset 6 0 2 0 :=
  fun h0 ↦ by have hd := dist_zero_of_mem_hex h0; rw [dist_self] at hd; norm_num at hd

private lemma figureFourReflectedPt_ne_zero :
    figureFourReflectedPt ≠ (0 : EuclideanSpace ℝ (Fin 2)) := fun h ↦ by
  have h1 := congrArg (· 1) h
  simp only [figureFourReflectedPt_apply, Fin.isValue, one_ne_zero, ↓reduceIte,
    PiLp.zero_apply] at h1
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

private lemma figureFourReflectedPt_notMem_hex :
    figureFourReflectedPt ∉ regularPolygonFinset 6 0 2 0 := fun hmem ↦ by
  have hd : dist figureFourReflectedPt 0 = 2 := dist_zero_of_mem_hex hmem
  have hsq : dist figureFourReflectedPt 0 ^ 2 = 12 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs, figureFourReflectedPt_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero, PiLp.zero_apply, sub_zero]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [hd] at hsq; norm_num at hsq

/-- `figureFourSet` contains `8` distinct planar points. -/
theorem card_figureFourSet : figureFourSet.card = 8 := by
  rw [figureFourSet_def, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    card_regularPolygonFinset (by decide : 3 ≤ 6) 0 (by norm_num : (0 : ℝ) < 2) 0]
  · exact figureFourReflectedPt_notMem_hex
  · rw [Finset.mem_insert]; push Not; exact ⟨figureFourReflectedPt_ne_zero.symm, zero_notMem_hex⟩

private lemma dist_figureFourReflectedPt_v1 :
    dist figureFourReflectedPt (Polygon.regular 6 0 2 0 1) = 2 := by
  refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
  rw [hex_vertex_one_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs, figureFourReflectedPt_apply, Fin.isValue, ↓reduceIte,
    one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private lemma dist_figureFourReflectedPt_v2 :
    dist figureFourReflectedPt (Polygon.regular 6 0 2 0 2) = 2 := by
  refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
  rw [hex_vertex_two_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs, figureFourReflectedPt_apply, Fin.isValue, ↓reduceIte,
    one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Distance `2` occurs at least `11` times (in fact at least `14` times) in `figureFourSet`. -/
theorem eleven_le_distMultiplicity_figureFourSet :
    11 ≤ distMultiplicity figureFourSet 2 := by
  classical
  have hstep2 : regularStepDist 6 2 1 = 2 := by
    rw [regularStepDist_apply,
      show (Real.pi * (1 : ℕ) / (6 : ℕ) : ℝ) = Real.pi / 6 by push_cast; ring,
      Real.sin_pi_div_six]
    norm_num
  have hH_mult : (distPairs (regularPolygonFinset 6 0 2 0) 2).card = 6 := by
    rw [← distMultiplicity_def]
    have hm := distMultiplicity_regularPolygonFinset (by decide : 3 ≤ 6) 0
      (by norm_num : (0 : ℝ) < 2) 0 le_rfl (by decide : 1 ≤ (6 - 1) / 2)
    rwa [hstep2] at hm
  let spokes : Finset (Finset (EuclideanSpace ℝ (Fin 2))) :=
    (regularPolygonFinset 6 0 2 0).image fun x ↦ ({0, x} : Finset (EuclideanSpace ℝ (Fin 2)))
  have hspokes_card : spokes.card = 6 := by
    rw [Finset.card_image_of_injOn,
      card_regularPolygonFinset (by decide : 3 ≤ 6) 0 (by norm_num : (0 : ℝ) < 2) 0]
    intro x hx y _ hxy
    have hx_mem : x ∈ ({0, y} : Finset (EuclideanSpace ℝ (Fin 2))) := by
      dsimp only at hxy; rw [← hxy]; simp
    rcases Finset.mem_insert.mp hx_mem with rfl | hy
    · exact False.elim (zero_notMem_hex hx)
    · exact Finset.mem_singleton.mp hy
  have hdisj : Disjoint spokes (distPairs (regularPolygonFinset 6 0 2 0) 2) := by
    refine Finset.disjoint_left.mpr fun p hp_sp hp_H ↦ ?_
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp_sp
    exact zero_notMem_hex ((subset_and_card_of_mem_distPairs hp_H).1 (by simp))
  let basePairs := spokes ∪ distPairs (regularPolygonFinset 6 0 2 0) 2
  have hbase_card : basePairs.card = 12 := by
    rw [Finset.card_union_of_disjoint hdisj, hspokes_card, hH_mult]
  have hw_not_base : ∀ u : EuclideanSpace ℝ (Fin 2),
      ({figureFourReflectedPt, u} : Finset _) ∉ basePairs := by
    intro u hmem
    rcases Finset.mem_union.mp hmem with hsp | hH
    · obtain ⟨x, hxH, hpair⟩ := Finset.mem_image.mp hsp
      have hw_in : figureFourReflectedPt ∈ ({0, x} : Finset (EuclideanSpace ℝ (Fin 2))) := by
        rw [hpair]; simp
      rcases Finset.mem_insert.mp hw_in with hw0 | hwx
      · exact figureFourReflectedPt_ne_zero hw0
      · rw [← Finset.mem_singleton.mp hwx] at hxH; exact figureFourReflectedPt_notMem_hex hxH
    · exact figureFourReflectedPt_notMem_hex ((subset_and_card_of_mem_distPairs hH).1 (by simp))
  have hv1_mem_H : Polygon.regular 6 0 2 0 1 ∈ regularPolygonFinset 6 0 2 0 :=
    mem_regularPolygonFinset_iff.mpr ⟨1, rfl⟩
  have hv2_mem_H : Polygon.regular 6 0 2 0 2 ∈ regularPolygonFinset 6 0 2 0 :=
    mem_regularPolygonFinset_iff.mpr ⟨2, rfl⟩
  have hv12_ne :
      ({figureFourReflectedPt, Polygon.regular 6 0 2 0 1} : Finset _) ≠
        {figureFourReflectedPt, Polygon.regular 6 0 2 0 2} := fun heq ↦ by
    have hv1_in : Polygon.regular 6 0 2 0 1 ∈
        ({figureFourReflectedPt, Polygon.regular 6 0 2 0 2} : Finset _) := by rw [← heq]; simp
    rcases Finset.mem_insert.mp hv1_in with h1 | h2
    · rw [h1] at hv1_mem_H; exact figureFourReflectedPt_notMem_hex hv1_mem_H
    · exact (injective_regular (by decide : 3 ≤ 6) 0 (by norm_num) 0).ne
        (by decide : (1 : Fin 6) ≠ 2) (Finset.mem_singleton.mp h2)
  let allPairs := insert ({figureFourReflectedPt, Polygon.regular 6 0 2 0 1} : Finset _)
    (insert ({figureFourReflectedPt, Polygon.regular 6 0 2 0 2} : Finset _) basePairs)
  have hall_card : allPairs.card = 14 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, hbase_card]
    · exact hw_not_base _
    · rw [Finset.mem_insert]; push Not; exact ⟨hv12_ne, hw_not_base _⟩
  have hH_sub : regularPolygonFinset 6 0 2 0 ⊆ figureFourSet := by
    rw [figureFourSet_def]; exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  have hw_mem : figureFourReflectedPt ∈ figureFourSet := by
    rw [figureFourSet_def]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ figureFourSet := by
    rw [figureFourSet_def]; exact Finset.mem_insert_self _ _
  have hall_sub : allPairs ⊆ distPairs figureFourSet 2 := by
    intro p hp
    simp only [allPairs, basePairs, Finset.mem_insert, Finset.mem_union] at hp
    rcases hp with rfl | rfl | hsp | hH
    · exact pair_mem_distPairs_iff.mpr ⟨hw_mem, hH_sub hv1_mem_H,
        fun h ↦ figureFourReflectedPt_notMem_hex (by rw [← h] at hv1_mem_H; exact hv1_mem_H),
        dist_figureFourReflectedPt_v1⟩
    · exact pair_mem_distPairs_iff.mpr ⟨hw_mem, hH_sub hv2_mem_H,
        fun h ↦ figureFourReflectedPt_notMem_hex (by rw [← h] at hv2_mem_H; exact hv2_mem_H),
        dist_figureFourReflectedPt_v2⟩
    · obtain ⟨x, hxH, rfl⟩ := Finset.mem_image.mp hsp
      refine pair_mem_distPairs_iff.mpr ⟨h0_mem, hH_sub hxH,
        fun h ↦ zero_notMem_hex (by rw [← h] at hxH; exact hxH), ?_⟩
      rw [dist_comm]; exact dist_zero_of_mem_hex hxH
    · exact distPairs_mono hH_sub 2 hH
  have h14 : 14 ≤ distMultiplicity figureFourSet 2 := by
    rw [distMultiplicity_def, ← hall_card]; exact Finset.card_le_card hall_sub
  omega

/-- Concrete verification of the 8-point configuration (`m = 3, n = 8`): `figureFourSet` has
cardinality `8`, realizes distance `2` at least `11` times, and satisfies
`HasRichDistances figureFourSet 1 11`. -/
theorem figure_four_eight_points :
    figureFourSet.card = 8 ∧ 11 ≤ distMultiplicity figureFourSet 2 ∧
      HasRichDistances figureFourSet 1 11 := by
  refine ⟨card_figureFourSet, eleven_le_distMultiplicity_figureFourSet, ?_⟩
  refine hasRichDistances_iff.mpr ⟨{2}, by simp, fun d hd ↦ ?_⟩
  rw [Finset.mem_singleton.mp hd]
  exact eleven_le_distMultiplicity_figureFourSet

/-- For `m = 0` and every positive even `n = 2 * q` (`1 ≤ q`), no `(2 * q)`-point planar set can
realize `(2 * q) / (2 * (0 + 1))` distinct distances each occurring at least `2 * q + 0` times. -/
theorem not_rich_distance_generalized_zero_even {q : ℕ} (hq : 1 ≤ q) :
    ¬ ∃ S : Finset (EuclideanSpace ℝ (Fin 2)),
      S.card = 2 * q ∧ HasRichDistances S ((2 * q) / (2 * (0 + 1))) (2 * q + 0) := by
  rintro ⟨S, hcard, hrich⟩
  rw [show (2 * q) / (2 * (0 + 1)) = q by omega, Nat.add_zero] at hrich
  obtain ⟨D, hDcard, hDmult⟩ := hasRichDistances_iff_card_eq.mp hrich
  have hlo : q * (2 * q) ≤ ∑ d ∈ D, distMultiplicity S d := by
    calc
      q * (2 * q) = ∑ _d ∈ D, 2 * q := by rw [Finset.sum_const, hDcard, smul_eq_mul]
      _ ≤ ∑ d ∈ D, distMultiplicity S d := Finset.sum_le_sum fun d hd ↦ hDmult d hd
  have hhi : ∑ d ∈ D, distMultiplicity S d ≤ (2 * q).choose 2 := by
    rw [← hcard]; exact sum_distMultiplicity_le_choose_two S D
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq
  have hchoose : (2 * (k + 1)).choose 2 = (k + 1) * (2 * k + 1) := by
    rw [Nat.choose_two_right, show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
      show 2 * (k + 1) * (2 * k + 1) = (k + 1) * (2 * k + 1) * 2 by ring,
      Nat.mul_div_cancel _ two_pos]
  rw [hchoose] at hhi
  nlinarith [hlo.trans hhi]

/-- For `m = 0` and `n = 2`, no 2-point planar set satisfies
`HasRichDistances S (2 / (2 * (0 + 1))) (2 + 0)`. -/
theorem not_rich_distance_generalized_zero_two :
    ¬ ∃ S : Finset (EuclideanSpace ℝ (Fin 2)),
      S.card = 2 ∧ HasRichDistances S (2 / (2 * (0 + 1))) (2 + 0) := by
  simpa using not_rich_distance_generalized_zero_even (q := 1) le_rfl

end FigureFourAndCounterexamples

end Papers.arxiv_2407_01174
