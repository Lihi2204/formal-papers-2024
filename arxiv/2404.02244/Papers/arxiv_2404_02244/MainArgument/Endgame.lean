module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, Ben Green, Freddie Manners,
   Terence Tao, "Marton's Conjecture in abelian groups with bounded torsion", arXiv:2404.02244,
   https://arxiv.org/abs/2404.02244v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02244.MainArgument.TorsionGrid
public import Papers.arxiv_2404_02244.MainArgument.GetBetter
public import Papers.arxiv_2404_02244.Multidistance.VerySmall
public import Papers.arxiv_2404_02244.Applications.CombinatorialPFR
public import Papers.arxiv_2404_02244.Applications.InverseU3
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Endgame Argument and Unconditional PFR Theorems

Formalization of the endgame argument (`Section 5`, `Proposition \label{thm-main-multi-dec}`),
the iterative multidistance reduction (`Proposition \label{thm-main-multi}`), and the
unconditional proofs of the entropic PFR theorem (`Theorem \label{main-entropy}`), Marton's
conjecture in bounded torsion abelian groups (`Theorem \label{mainthm}`), and the polynomial
Gowers $U^3$ inverse theorem in odd prime characteristic (`Corollary \label{inverse-cor}`) of
`arXiv:2404.02244` under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2404_02244.thm_main_multi_dec`: multidistance decrement proposition
  (`Proposition \label{thm-main-multi-dec}`).
- `Papers.arxiv_2404_02244.thm_main_multi`: multidistance subgroup approximation
  (`Proposition \label{thm-main-multi}`).
- `Papers.arxiv_2404_02244.entropic_pfr_bounded_torsion` and
  `Papers.arxiv_2404_02244.entropicPFRBoundedTorsion_holds`: unconditional entropic PFR theorem
  (`Theorem \label{main-entropy}`).
- `Papers.arxiv_2404_02244.marton_conjecture_bounded_torsion` and
  `Papers.arxiv_2404_02244.combinatorialPFRBoundedTorsion_holds`: unconditional combinatorial PFR
  theorem (`Theorem \label{mainthm}`).
- `Papers.arxiv_2404_02244.gowers_u3_inverse_odd_prime`: unconditional polynomial Gowers $U^3$
  inverse theorem in odd prime characteristic (`Corollary \label{inverse-cor}`).

## Source correspondence
- `main.tex`: `Theorem \label{mainthm}`,
  `Corollary \label{inverse-cor}`, `Theorem \label{main-entropy}`,
  `Proposition \label{thm-main-multi}`, `Proposition \label{thm-main-multi-dec}`,
  and Section 5 endgame (`main.tex:939-988`).

## Formalization Notes
None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Pointwise
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2404_02244

section Helpers

/-- Fiber decomposition of conditional mutual information for a finitely supported `P`. -/
private lemma condMutualInfoRV_eq_sum_fiber {Ω α β γ : Type*}
    {P : PMF Ω} (hP : IsFinSupp P) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfoRV P X Y Z =
      ∑ z ∈ (hP.map Z).toFinset,
        @dite ℝ (∃ ω ∈ Z ⁻¹' {z}, ω ∈ P.support) (Classical.propDecidable _)
          (fun hz ↦ ((P.map Z) z).toReal * mutualInfoRV (P.filter (Z ⁻¹' {z}) hz) X Y)
          (fun _ ↦ 0) := by
  rw [condMutualInfoRV_def,
    condEntropyRV_eq_sum_fiber_of_isFinSupp hP X Z,
    condEntropyRV_eq_sum_fiber_of_isFinSupp hP Y Z,
    condEntropyRV_eq_sum_fiber_of_isFinSupp hP (fun ω ↦ (X ω, Y ω)) Z,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : ∃ ω ∈ Z ⁻¹' {z}, ω ∈ P.support
  · simp only [hz, ↓reduceDIte, mutualInfoRV_def, entropyRV_def]
    ring
  · simp only [hz, ↓reduceDIte]
    ring

/-- Sum of two iterated sumsets stays inside the combined iterated sumset. -/
private lemma iterSumSet_add_subset {G : Type*} [AddCommMonoid G] (S : Set G) :
    ∀ a b : ℕ, iterSumSet a S + iterSumSet b S ⊆ iterSumSet (a + b) S
  | a, 0 => by
    intro x hx
    rw [iterSumSet_zero] at hx
    rw [add_zero]
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    rw [Set.mem_singleton_iff] at hv
    simpa [hv] using hu
  | a, b + 1 => by
    intro x hx
    rw [iterSumSet_succ] at hx
    obtain ⟨u, hu, v, ⟨w, hw, y, hy, rfl⟩, rfl⟩ := hx
    rw [← Nat.add_assoc, iterSumSet_succ]
    refine ⟨u + w, iterSumSet_add_subset S a b ⟨u, hu, w, hw, rfl⟩, y, hy, ?_⟩
    dsimp only
    abel_nf

/-- Nested iterated sumsets satisfy `iterSumSet a (iterSumSet b S) ⊆ iterSumSet (a * b) S`. -/
private lemma iterSumSet_iterSumSet_subset {G : Type*} [AddCommMonoid G] (S : Set G) :
    ∀ a b : ℕ, iterSumSet a (iterSumSet b S) ⊆ iterSumSet (a * b) S
  | 0, _ => by
    simp only [Nat.zero_mul, iterSumSet_zero, Subset.rfl]
  | a + 1, b => by
    intro x hx
    rw [iterSumSet_succ] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    have hu' : u ∈ iterSumSet (a * b) S := iterSumSet_iterSumSet_subset S a b hu
    have hmul : (a + 1) * b = a * b + b := by ring
    rw [hmul]
    exact iterSumSet_add_subset S (a * b) b ⟨u, hu', v, hv, rfl⟩

/-- Six-fold pointwise sum of `iterSumSet b S` lies in `iterSumSet (6 * b) S`. -/
private lemma six_sum_iterSumSet_subset {G : Type*} [AddCommMonoid G] (S : Set G) (b : ℕ) :
    iterSumSet b S + iterSumSet b S + iterSumSet b S +
      iterSumSet b S + iterSumSet b S + iterSumSet b S ⊆ iterSumSet (6 * b) S := by
  have h6 : iterSumSet 6 (iterSumSet b S) =
      iterSumSet b S + iterSumSet b S + iterSumSet b S +
        iterSumSet b S + iterSumSet b S + iterSumSet b S := by
    simp only [iterSumSet_succ, iterSumSet_zero, Set.singleton_zero, zero_add]
  rw [← h6]
  exact iterSumSet_iterSumSet_subset S 6 b

/-- Constant-tuple multidistance bound for `PMF`s:
`multidistPMF (fun _ : Fin m ↦ q) ≤ m * ruzsaDistPMF q q`. -/
private lemma multidistPMF_const_le {G : Type*} [AddCommGroup G]
    {m : ℕ} (hm : 1 ≤ m) {q : PMF G} (hq : IsFinSupp q) :
    multidistPMF (fun _ : Fin m ↦ q) ≤ (m : ℝ) * ruzsaDistPMF q q := by
  have _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have h := multidist_const_le_mul_ruzsaDist_self (ι := Fin m) hq
    (fun (_ : Fin m) ↦ (id : G → G)) ⟨0, by omega⟩ (fun _ ↦ rfl)
  rw [multidistRV_apply, ruzsaDistRV_def, Fintype.card_fin] at h
  simpa [PMF.map_id] using h

/-- Elementary inequality `Real.log m / Real.log 2 ≤ m` for `m ≥ 2`. -/
private lemma log_div_log_two_le {m : ℕ} (hm : 2 ≤ m) :
    Real.log (m : ℝ) / Real.log 2 ≤ (m : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ hlog2_pos]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_le_pow : (m : ℝ) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast Nat.lt_two_pow_self.le
  calc Real.log (m : ℝ)
      ≤ Real.log ((2 : ℝ) ^ m) := Real.log_le_log hm_pos hm_le_pow
    _ = (m : ℝ) * Real.log 2 := Real.log_pow 2 m

/-- Elementary cube lower bound `(8 : ℝ) ≤ (m : ℝ) ^ 3` for `m ≥ 2`. -/
private lemma eight_le_cast_cube {m : ℕ} (hm : 2 ≤ m) : (8 : ℝ) ≤ (m : ℝ) ^ 3 := by
  calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
    _ ≤ (m : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hm) 3

/-- Elementary bound `(m : ℝ) ≤ (m : ℝ) ^ 3` for `m ≥ 2`. -/
private lemma cast_le_cast_cube {m : ℕ} (hm : 2 ≤ m) : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm_ge1
  calc (m : ℝ) = (m : ℝ) * 1 := (mul_one _).symm
    _ ≤ (m : ℝ) * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hm2 (by positivity)
    _ = (m : ℝ) ^ 3 := by ring

/-- Canonical minimal symmetric support containing `0` and all `(p i).support`. -/
private def canonicalSymmSupp {G : Type*} [AddCommGroup G] {m : ℕ} (p : Fin m → PMF G) : Set G :=
  {0} ∪ ⋃ i : Fin m, ((p i).support : Set G) ∪ Neg.neg '' ((p i).support : Set G)

private lemma zero_mem_canonicalSymmSupp {G : Type*} [AddCommGroup G] {m : ℕ}
    (p : Fin m → PMF G) : (0 : G) ∈ canonicalSymmSupp p :=
  Or.inl (Set.mem_singleton 0)

private lemma canonicalSymmSupp_symm {G : Type*} [AddCommGroup G] {m : ℕ}
    (p : Fin m → PMF G) : ∀ x ∈ canonicalSymmSupp p, -x ∈ canonicalSymmSupp p := by
  rintro x (hx0 | hxu)
  · rw [Set.mem_singleton_iff] at hx0
    rw [hx0, neg_zero]
    exact zero_mem_canonicalSymmSupp p
  · rw [Set.mem_iUnion] at hxu
    obtain ⟨i, hx | ⟨y, hy, rfl⟩⟩ := hxu
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i, Or.inr ⟨x, hx, rfl⟩⟩)
    · rw [neg_neg]
      exact Or.inr (Set.mem_iUnion.mpr ⟨i, Or.inl hy⟩)

private lemma support_subset_canonicalSymmSupp {G : Type*} [AddCommGroup G] {m : ℕ}
    (p : Fin m → PMF G) (i : Fin m) : ((p i).support : Set G) ⊆ canonicalSymmSupp p :=
  fun _ hx ↦ Or.inr (Set.mem_iUnion.mpr ⟨i, Or.inl hx⟩)

private lemma canonicalSymmSupp_subset {G : Type*} [AddCommGroup G] {m : ℕ}
    {p : Fin m → PMF G} {S : Set G} (h0 : (0 : G) ∈ S) (hS_symm : ∀ x ∈ S, -x ∈ S)
    (hp_supp : ∀ i, ((p i).support : Set G) ⊆ S) : canonicalSymmSupp p ⊆ S := by
  rintro x (hx0 | hxu)
  · rw [Set.mem_singleton_iff] at hx0
    rwa [hx0]
  · rw [Set.mem_iUnion] at hxu
    obtain ⟨i, hx | ⟨y, hy, rfl⟩⟩ := hxu
    · exact hp_supp i hx
    · exact hS_symm y (hp_supp i hy)

end Helpers

section MainArgument

/-- **Multidistance decrement proposition (`Proposition \label{thm-main-multi-dec}`)**:
in a torsion-`m` abelian group (`m ≥ 2`), with `η = (1 / 200) / m^3`, any tuple `p` of finitely
supported `G`-valued distributions with `0 < multidistPMF p` admits a tuple `p'` of finitely
supported distributions satisfying
`multidistPMF p' ≤ (1 - η) * multidistPMF p - η * ∑ i, ruzsaDistPMF (p i) (p' i)`.
Moreover, for every symmetric set `S` containing `0` and all `(p i).support`, every `(p' i)` is
supported in `iterSumSet (m ^ 3) S`. -/
theorem thm_main_multi_dec {G : Type*} [AddCommGroup G]
    {m : ℕ} (hm : 2 ≤ m) (htors : ∀ g : G, m • g = 0)
    {p : Fin m → PMF G} (hp : ∀ i, IsFinSupp (p i))
    (hpos : 0 < multidistPMF p) :
    let η : ℝ := (1 / 200 : ℝ) / (m : ℝ) ^ 3
    ∃ p' : Fin m → PMF G, (∀ i, IsFinSupp (p' i)) ∧
      multidistPMF p' ≤ (1 - η) * multidistPMF p - η * ∑ i, ruzsaDistPMF (p i) (p' i) ∧
      ∀ {S : Set G}, (0 : G) ∈ S → (∀ x ∈ S, -x ∈ S) →
        (∀ i, ((p i).support : Set G) ⊆ S) →
        ∀ i, ((p' i).support : Set G) ⊆ iterSumSet (m ^ 3) S := by
  classical
  intro η
  let S₀ : Set G := canonicalSymmSupp p
  have h0S₀ : (0 : G) ∈ S₀ := zero_mem_canonicalSymmSupp p
  have hp_S₀ : ∀ i, ((p i).support : Set G) ⊆ S₀ := support_subset_canonicalSymmSupp p
  let k : ℝ := multidistPMF p
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  -- Prove existence of `p'` supported in `iterSumSet (m ^ 3) S₀` by contradiction
  suffices hex : ∃ p' : Fin m → PMF G, (∀ i, IsFinSupp (p' i)) ∧
      (∀ i, ((p' i).support : Set G) ⊆ iterSumSet (m ^ 3) S₀) ∧
      multidistPMF p' ≤ (1 - η) * k - η * ∑ i, ruzsaDistPMF (p i) (p' i) by
    obtain ⟨p', hp', hp'_S₀, hdec⟩ := hex
    refine ⟨p', hp', hdec, fun {S} h0 hS_symm hp_supp i ↦ ?_⟩
    exact (hp'_S₀ i).trans (iterSumSet_mono (canonicalSymmSupp_subset h0 hS_symm hp_supp) (m ^ 3))
  by_contra hcontra
  push Not at hcontra
  have hno : NoMultidistDecrement p S₀ η k := by
    rw [noMultidistDecrement_def]
    intro p' hp' hp'_supp
    exact le_of_lt (hcontra p' hp' hp'_supp)
  let P_grid := gridPMF hm hp
  have hP_grid : IsFinSupp P_grid := gridPMF_isFinSupp hm hp
  let W := gridTotalSum hm (G := G)
  let Z₁ := gridZ1 hm (G := G)
  let Z₂ := gridZ2 hm (G := G)
  let Z₃ := gridZ3 hm (G := G)
  -- Pairwise conditional mutual information bounds (`Proposition \label{prop:52}`)
  obtain ⟨hI12, hI23, hI13⟩ :=
    grid_pairwise_condMutualInfo_le hm hp h0S₀ hp_S₀ hη_pos rfl hno
  -- Ruzsa distance bound for `Z₂ | W` (`Lemma \label{lem:ruzsa-w-z}`)
  have hRz := (ruzsa_w_z_bounds hm hp rfl).2.2.2
  -- Fiber-wise application of `exists_improved_ruzsaDist` (`Proposition \label{get-better}`)
  have hfiber : ∀ w ∈ (hP_grid.map W).toFinset,
      ∀ (hw : ∃ ω ∈ W ⁻¹' {w}, ω ∈ P_grid.support),
        (1 - η) * k ≤
          (m : ℝ) * (2 + η / 2) *
            (mutualInfoRV (P_grid.filter (W ⁻¹' {w}) hw) Z₁ Z₂ +
             mutualInfoRV (P_grid.filter (W ⁻¹' {w}) hw) Z₁ Z₃ +
             mutualInfoRV (P_grid.filter (W ⁻¹' {w}) hw) Z₂ Z₃) +
          η * ∑ i : Fin m,
            ruzsaDistRV (p i) id (P_grid.filter (W ⁻¹' {w}) hw) Z₂ := by
    intro w _ hw
    let P_w := P_grid.filter (W ⁻¹' {w}) hw
    have hP_w : IsFinSupp P_w := hP_grid.filter (W ⁻¹' {w}) hw
    let Q_w : PMF (GridΩ m G × (Fin m → G)) := P_w.prod (prodFinsetPMF hp)
    have hQ_w : IsFinSupp Q_w := hP_w.prod (isFinSupp_prodFinsetPMF hp)
    let T₁ : GridΩ m G × (Fin m → G) → G := Z₁ ∘ Prod.fst
    let T₂ : GridΩ m G × (Fin m → G) → G := Z₂ ∘ Prod.fst
    let T₃ : GridΩ m G × (Fin m → G) → G := Z₃ ∘ Prod.fst
    let Y : Fin m → GridΩ m G × (Fin m → G) → G := fun i u ↦ u.2 i
    have hsum0 : ∀ u ∈ Q_w.support, T₁ u + T₂ u + T₃ u = 0 :=
      fun u _ ↦ gridZ1_add_gridZ2_add_gridZ3_eq_zero hm htors u.1
    have hα_pos : 0 < η / (m : ℝ) := div_pos hη_pos hm_pos
    obtain ⟨q_w, hq_w, hq_supp, hq_ineq⟩ :=
      exists_improved_ruzsaDist hQ_w hsum0 Y hα_pos
    have hmap_Y : ∀ i : Fin m, Q_w.map (Y i) = p i := fun i ↦ by
      change (P_w.prod (prodFinsetPMF hp)).map ((fun f : Fin m → G ↦ f i) ∘ Prod.snd) = p i
      rw [← PMF.map_comp, map_snd_prod_pmf, prodFinsetPMF_map_eval]
    have hmap_T2 : Q_w.map T₂ = P_w.map Z₂ := by
      change (P_w.prod (prodFinsetPMF hp)).map (Z₂ ∘ Prod.fst) = P_w.map Z₂
      rw [← PMF.map_comp, map_fst_prod_pmf]
    have hI_eq : ∀ (A B : GridΩ m G → G),
        mutualInfoRV Q_w (A ∘ Prod.fst) (B ∘ Prod.fst) = mutualInfoRV P_w A B := fun A B ↦ by
      rw [mutualInfoRV_def, mutualInfoRV_def,
        entropyRV_def, entropyRV_def, entropyRV_def,
        entropyRV_def, entropyRV_def, entropyRV_def]
      have hA : Q_w.map (A ∘ Prod.fst) = P_w.map A := by
        rw [← PMF.map_comp, map_fst_prod_pmf]
      have hB : Q_w.map (B ∘ Prod.fst) = P_w.map B := by
        rw [← PMF.map_comp, map_fst_prod_pmf]
      have hAB : Q_w.map (fun u ↦ ((A ∘ Prod.fst) u, (B ∘ Prod.fst) u)) =
          P_w.map (fun ω ↦ (A ω, B ω)) := by
        change Q_w.map ((fun ω ↦ (A ω, B ω)) ∘ Prod.fst) = P_w.map (fun ω ↦ (A ω, B ω))
        rw [← PMF.map_comp, map_fst_prod_pmf]
      rw [hA, hB, hAB]
    have hq_S₀ : (q_w.support : Set G) ⊆ iterSumSet (m ^ 3) S₀ := by
      intro x hx
      have hx1 : x ∈ (P_w.map Z₂).support := by
        rw [← hmap_T2]
        exact hq_supp hx
      rw [PMF.support_map] at hx1
      obtain ⟨ω, hω, rfl⟩ := hx1
      have hω_grid : ω ∈ P_grid.support := by
        rw [PMF.support_filter] at hω
        exact hω.2
      exact gridZ2_mem_iterSumSet hm hp h0S₀ hp_S₀ hω_grid
    have hno_qw : (1 - η) * k - η * ∑ i : Fin m, ruzsaDistPMF (p i) q_w ≤
        multidistPMF (fun _ : Fin m ↦ q_w) :=
      (noMultidistDecrement_def p S₀ η k).mp hno (fun _ ↦ q_w) (fun _ ↦ hq_w) (fun _ ↦ hq_S₀)
    have hmd_qw : multidistPMF (fun _ : Fin m ↦ q_w) ≤ (m : ℝ) * ruzsaDistPMF q_w q_w :=
      multidistPMF_const_le (by omega) hq_w
    have hR_eq : ∀ i : Fin m,
        ruzsaDistRV Q_w (Y i) Q_w T₂ = ruzsaDistRV (p i) id P_w Z₂ := fun i ↦ by
      rw [ruzsaDistRV_def, ruzsaDistRV_def, hmap_Y i, hmap_T2, PMF.map_id]
    simp only [hmap_Y, hR_eq] at hq_ineq
    dsimp only [T₁, T₂, T₃] at hq_ineq
    simp only [hI_eq Z₁ Z₂, hI_eq Z₁ Z₃, hI_eq Z₂ Z₃] at hq_ineq
    have hmul := mul_le_mul_of_nonneg_left hq_ineq hm_pos.le
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hsimp_lhs : (m : ℝ) * (ruzsaDistPMF q_w q_w +
          η / (m : ℝ) * ∑ i : Fin m, ruzsaDistPMF (p i) q_w) =
        (m : ℝ) * ruzsaDistPMF q_w q_w + η * ∑ i : Fin m, ruzsaDistPMF (p i) q_w := by
      field_simp [hm_ne]
    have hsimp_rhs : (m : ℝ) * ((2 + η / (m : ℝ) * (m : ℝ) / 2) *
          (mutualInfoRV P_w Z₁ Z₂ + mutualInfoRV P_w Z₁ Z₃ + mutualInfoRV P_w Z₂ Z₃) +
          η / (m : ℝ) * ∑ i : Fin m, ruzsaDistRV (p i) id P_w Z₂) =
        (m : ℝ) * (2 + η / 2) *
          (mutualInfoRV P_w Z₁ Z₂ + mutualInfoRV P_w Z₁ Z₃ + mutualInfoRV P_w Z₂ Z₃) +
        η * ∑ i : Fin m, ruzsaDistRV (p i) id P_w Z₂ := by
      field_simp [hm_ne]
    rw [hsimp_lhs, hsimp_rhs] at hmul
    linarith
  -- Average the fiber inequality over `w` weighted by `(P_grid.map W) w`
  have havg : (1 - η) * k ≤
      (m : ℝ) * (2 + η / 2) *
        (condMutualInfoRV P_grid Z₁ Z₂ W +
         condMutualInfoRV P_grid Z₁ Z₃ W +
         condMutualInfoRV P_grid Z₂ Z₃ W) +
      η * ∑ i : Fin m, condRuzsaDistRV (p i) id P_grid hP_grid Z₂ W := by
    have hsum_ineq :
        ∑ w ∈ (hP_grid.map W).toFinset, ((P_grid.map W) w).toReal * ((1 - η) * k) ≤
        ∑ w ∈ (hP_grid.map W).toFinset,
          @dite ℝ (∃ ω ∈ W ⁻¹' {w}, ω ∈ P_grid.support) (Classical.propDecidable _)
            (fun hw ↦ ((P_grid.map W) w).toReal *
              ((m : ℝ) * (2 + η / 2) *
                (mutualInfoRV (P_grid.filter (W ⁻¹' {w}) hw) Z₁ Z₂ +
                 mutualInfoRV (P_grid.filter (W ⁻¹' {w}) hw) Z₁ Z₃ +
                 mutualInfoRV (P_grid.filter (W ⁻¹' {w}) hw) Z₂ Z₃) +
               η * ∑ i : Fin m, ruzsaDistRV (p i) id (P_grid.filter (W ⁻¹' {w}) hw) Z₂))
            (fun _ ↦ 0) := by
      refine Finset.sum_le_sum fun w hw_mem ↦ ?_
      have hw_supp : w ∈ (P_grid.map W).support := (hP_grid.map W).mem_toFinset.mp hw_mem
      rw [PMF.support_map] at hw_supp
      obtain ⟨ω, hω, hWω⟩ := hw_supp
      have hw_ex : ∃ ω ∈ W ⁻¹' {w}, ω ∈ P_grid.support := ⟨ω, hWω, hω⟩
      simp only [hw_ex, ↓reduceDIte]
      exact mul_le_mul_of_nonneg_left (hfiber w hw_mem hw_ex) ENNReal.toReal_nonneg
    have hlhs_eq :
        ∑ w ∈ (hP_grid.map W).toFinset, ((P_grid.map W) w).toReal * ((1 - η) * k) =
          (1 - η) * k := by
      rw [← Finset.sum_mul, sum_toReal_toFinset_eq_one (hP_grid.map W), one_mul]
    have hrhs_eq :
        (∑ w ∈ (hP_grid.map W).toFinset,
          @dite ℝ (∃ ω ∈ W ⁻¹' {w}, ω ∈ P_grid.support) (Classical.propDecidable _)
            (fun hw ↦ ((P_grid.map W) w).toReal *
              ((m : ℝ) * (2 + η / 2) *
                (mutualInfoRV (P_grid.filter (W ⁻¹' {w}) hw) Z₁ Z₂ +
                 mutualInfoRV (P_grid.filter (W ⁻¹' {w}) hw) Z₁ Z₃ +
                 mutualInfoRV (P_grid.filter (W ⁻¹' {w}) hw) Z₂ Z₃) +
               η * ∑ i : Fin m, ruzsaDistRV (p i) id (P_grid.filter (W ⁻¹' {w}) hw) Z₂))
            (fun _ ↦ 0)) =
        (m : ℝ) * (2 + η / 2) *
          (condMutualInfoRV P_grid Z₁ Z₂ W +
           condMutualInfoRV P_grid Z₁ Z₃ W +
           condMutualInfoRV P_grid Z₂ Z₃ W) +
        η * ∑ i : Fin m, condRuzsaDistRV (p i) id P_grid hP_grid Z₂ W := by
      rw [condMutualInfoRV_eq_sum_fiber hP_grid Z₁ Z₂ W,
        condMutualInfoRV_eq_sum_fiber hP_grid Z₁ Z₃ W,
        condMutualInfoRV_eq_sum_fiber hP_grid Z₂ Z₃ W]
      have hcondR : ∑ i : Fin m, condRuzsaDistRV (p i) id P_grid hP_grid Z₂ W =
          ∑ w ∈ (hP_grid.map W).toFinset,
            @dite ℝ (∃ ω ∈ W ⁻¹' {w}, ω ∈ P_grid.support) (Classical.propDecidable _)
              (fun hw ↦ ((P_grid.map W) w).toReal *
                ∑ i : Fin m, ruzsaDistRV (p i) id (P_grid.filter (W ⁻¹' {w}) hw) Z₂)
              (fun _ ↦ 0) := by
        simp_rw [condRuzsaDistRV_def]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        by_cases hw : ∃ ω ∈ W ⁻¹' {w}, ω ∈ P_grid.support
        · simp only [hw, ↓reduceDIte, Finset.mul_sum, ruzsaDistRV_def]
        · simp only [hw, ↓reduceDIte, Finset.sum_const_zero]
      rw [hcondR, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hw : ∃ ω ∈ W ⁻¹' {w}, ω ∈ P_grid.support
      · simp only [hw, ↓reduceDIte]
        ring
      · simp only [hw, ↓reduceDIte]
        ring
    linarith
  -- Final arithmetic contradiction from `η = (1 / 200) / m^3`
  have hδ_le : condMutualInfoRV P_grid Z₁ Z₂ W +
      condMutualInfoRV P_grid Z₁ Z₃ W + condMutualInfoRV P_grid Z₂ Z₃ W ≤
      15 * (m : ℝ) ^ 2 * η * k := by
    have h1 : condMutualInfoRV P_grid Z₁ Z₂ W +
        condMutualInfoRV P_grid Z₁ Z₃ W + condMutualInfoRV P_grid Z₂ Z₃ W ≤
        6 * (m : ℝ) * (2 * (m : ℝ) + 1) * η * k := by linarith
    have h2 : 6 * (m : ℝ) * (2 * (m : ℝ) + 1) ≤ 15 * (m : ℝ) ^ 2 := by nlinarith
    have hηk : 0 ≤ η * k := mul_nonneg hη_pos.le hpos.le
    calc condMutualInfoRV P_grid Z₁ Z₂ W +
          condMutualInfoRV P_grid Z₁ Z₃ W + condMutualInfoRV P_grid Z₂ Z₃ W
        ≤ (6 * (m : ℝ) * (2 * (m : ℝ) + 1)) * (η * k) := by linarith
      _ ≤ (15 * (m : ℝ) ^ 2) * (η * k) := mul_le_mul_of_nonneg_right h2 hηk
      _ = 15 * (m : ℝ) ^ 2 * η * k := by ring
  have hm3_ge8 : (8 : ℝ) ≤ (m : ℝ) ^ 3 := eight_le_cast_cube hm
  have hη_le : η ≤ 1 / 1600 := by
    dsimp only [η]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h1mη : (1 / 2 : ℝ) * k ≤ (1 - η) * k := by nlinarith
  have hI_term : (m : ℝ) * (2 + η / 2) *
      (condMutualInfoRV P_grid Z₁ Z₂ W +
       condMutualInfoRV P_grid Z₁ Z₃ W + condMutualInfoRV P_grid Z₂ Z₃ W) ≤
      45 * (m : ℝ) ^ 3 * η * k := by
    have hcoef : (m : ℝ) * (2 + η / 2) ≤ 3 * (m : ℝ) := by nlinarith
    have hδ_nonneg : 0 ≤ condMutualInfoRV P_grid Z₁ Z₂ W +
        condMutualInfoRV P_grid Z₁ Z₃ W + condMutualInfoRV P_grid Z₂ Z₃ W :=
      add_nonneg
        (add_nonneg (condMutualInfoRV_nonneg_of_isFinSupp hP_grid Z₁ Z₂ W)
          (condMutualInfoRV_nonneg_of_isFinSupp hP_grid Z₁ Z₃ W))
        (condMutualInfoRV_nonneg_of_isFinSupp hP_grid Z₂ Z₃ W)
    calc (m : ℝ) * (2 + η / 2) *
          (condMutualInfoRV P_grid Z₁ Z₂ W +
           condMutualInfoRV P_grid Z₁ Z₃ W + condMutualInfoRV P_grid Z₂ Z₃ W)
        ≤ (3 * (m : ℝ)) * (15 * (m : ℝ) ^ 2 * η * k) :=
          mul_le_mul hcoef hδ_le hδ_nonneg (by positivity)
      _ = 45 * (m : ℝ) ^ 3 * η * k := by ring
  have hR_term : η * ∑ i : Fin m, condRuzsaDistRV (p i) id P_grid hP_grid Z₂ W ≤
      15 * (m : ℝ) ^ 3 * η * k := by
    have hlog := log_div_log_two_le hm
    have hRz' : ∑ i : Fin m, condRuzsaDistRV (p i) id P_grid hP_grid Z₂ W ≤
        15 * (m : ℝ) ^ 3 * k := by
      calc ∑ i : Fin m, condRuzsaDistRV (p i) id P_grid hP_grid Z₂ W
          ≤ 15 * ((m : ℝ) ^ 2 * (Real.log (m : ℝ) / Real.log 2)) * k := hRz
        _ ≤ 15 * ((m : ℝ) ^ 2 * (m : ℝ)) * k := by
            refine mul_le_mul_of_nonneg_right ?_ hpos.le
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = 15 * (m : ℝ) ^ 3 * k := by ring
    calc η * ∑ i : Fin m, condRuzsaDistRV (p i) id P_grid hP_grid Z₂ W
        ≤ η * (15 * (m : ℝ) ^ 3 * k) := mul_le_mul_of_nonneg_left hRz' hη_pos.le
      _ = 15 * (m : ℝ) ^ 3 * η * k := by ring
  have hm3η : (m : ℝ) ^ 3 * η = 1 / 200 := by
    dsimp only [η]
    have hm3_ne : (m : ℝ) ^ 3 ≠ 0 := by positivity
    field_simp [hm3_ne]
  have htot : (1 / 2 : ℝ) * k ≤ (3 / 10 : ℝ) * k := by
    calc (1 / 2 : ℝ) * k
        ≤ (1 - η) * k := h1mη
      _ ≤ 45 * (m : ℝ) ^ 3 * η * k + 15 * (m : ℝ) ^ 3 * η * k := by linarith
      _ = 60 * ((m : ℝ) ^ 3 * η) * k := by ring
      _ = (3 / 10 : ℝ) * k := by rw [hm3η]; ring
  linarith

/-- Iterative step invariant for the proof of `thm_main_multi`. -/
private lemma iter_multidist_reduction {G : Type*} [AddCommGroup G]
    {m : ℕ} (hm : 2 ≤ m) (htors : ∀ g : G, m • g = 0)
    {p : Fin m → PMF G} (hp : ∀ i, IsFinSupp (p i)) (s : ℕ) :
    let η : ℝ := (1 / 200 : ℝ) / (m : ℝ) ^ 3
    let c₀ : ℝ := (1 / 10000000000 : ℝ)
    let k : ℝ := multidistPMF p
    ∃ (t : ℕ) (q : Fin m → PMF G),
      t ≤ s ∧
      (∀ i, IsFinSupp (q i)) ∧
      (∀ i, ((q i).support : Set G) ⊆ iterSumSet (m ^ (3 * t)) (canonicalSymmSupp p)) ∧
      multidistPMF q ≤ k ∧
      ((t = s ∧ multidistPMF q ≤ (1 - η) ^ s * k) ∨ multidistPMF q < c₀) ∧
      ∀ (r : PMF G), IsFinSupp r →
        ∑ i : Fin m, ruzsaDistPMF (p i) r ≤
          ∑ i : Fin m, ruzsaDistPMF (q i) r + (1 / η) * (k - multidistPMF q) := by
  intro η c₀ k
  have _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hη_le1 : η ≤ 1 := by
    dsimp only [η]
    rw [div_le_iff₀ (by positivity)]
    have := eight_le_cast_cube hm
    linarith
  have h1mη_nonneg : 0 ≤ 1 - η := by linarith
  induction s with
  | zero =>
    refine ⟨0, p, le_rfl, hp, fun i ↦ ?_, by dsimp only [k]; exact le_rfl,
      Or.inl ⟨rfl, by simp [k]⟩, fun r _ ↦ by simp [k]⟩
    simpa [iterSumSet_one] using support_subset_canonicalSymmSupp p i
  | succ s ih =>
    obtain ⟨t, q, hts, hq, hq_supp, hq_le_k, hdisj, htele⟩ := ih
    by_cases hsmall : multidistPMF q < c₀
    · exact ⟨t, q, hts.trans (Nat.le_succ s), hq, hq_supp, hq_le_k, Or.inr hsmall, htele⟩
    · push Not at hsmall
      have hleft : t = s ∧ multidistPMF q ≤ (1 - η) ^ s * k := hdisj.resolve_right (by linarith)
      have hq_pos : 0 < multidistPMF q := lt_of_lt_of_le (by dsimp only [c₀]; norm_num) hsmall
      obtain ⟨q', hq', hdec, hq'_supp_all⟩ := thm_main_multi_dec hm htors hq hq_pos
      have hsum_nonneg : 0 ≤ ∑ i : Fin m, ruzsaDistPMF (q i) (q' i) :=
        Finset.sum_nonneg fun i _ ↦ ruzsaDistPMF_nonneg (hq i) (hq' i)
      have hq'_le_dec : multidistPMF q' ≤ (1 - η) * multidistPMF q := by
        have : 0 ≤ η * ∑ i : Fin m, ruzsaDistPMF (q i) (q' i) :=
          mul_nonneg hη_pos.le hsum_nonneg
        linarith
      have hq'_le_k : multidistPMF q' ≤ k := by
        calc multidistPMF q'
            ≤ (1 - η) * multidistPMF q := hq'_le_dec
          _ ≤ 1 * multidistPMF q := mul_le_mul_of_nonneg_right (by linarith) hq_pos.le
          _ = multidistPMF q := one_mul _
          _ ≤ k := hq_le_k
      have hq'_pow : multidistPMF q' ≤ (1 - η) ^ (s + 1) * k := by
        calc multidistPMF q'
            ≤ (1 - η) * multidistPMF q := hq'_le_dec
          _ ≤ (1 - η) * ((1 - η) ^ s * k) :=
              mul_le_mul_of_nonneg_left hleft.2 h1mη_nonneg
          _ = (1 - η) ^ (s + 1) * k := by rw [pow_succ']; ring
      have hq'_supp : ∀ i, ((q' i).support : Set G) ⊆
          iterSumSet (m ^ (3 * (t + 1))) (canonicalSymmSupp p) := by
        intro i
        have hstep := hq'_supp_all
          (zero_mem_iterSumSet (zero_mem_canonicalSymmSupp p) _)
          (fun x hx ↦ iterSumSet_symm (canonicalSymmSupp_symm p) _ hx)
          hq_supp i
        have hnest := iterSumSet_iterSumSet_subset (canonicalSymmSupp p) (m ^ 3) (m ^ (3 * t))
        have hexp : m ^ 3 * m ^ (3 * t) = m ^ (3 * (t + 1)) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hexp] at hnest
        exact hstep.trans hnest
      have hstep_dist : ∑ i : Fin m, ruzsaDistPMF (q i) (q' i) ≤
          (1 / η) * (multidistPMF q - multidistPMF q') := by
        have h1 : η * ∑ i : Fin m, ruzsaDistPMF (q i) (q' i) ≤
            multidistPMF q - multidistPMF q' := by
          have : 0 ≤ η * multidistPMF q := mul_nonneg hη_pos.le hq_pos.le
          linarith
        rw [one_div, inv_mul_eq_div, le_div_iff₀' hη_pos]
        exact h1
      refine ⟨t + 1, q', Nat.succ_le_succ hts, hq', hq'_supp, hq'_le_k,
        Or.inl ⟨by omega, hq'_pow⟩, fun r hr ↦ ?_⟩
      have htri : ∑ i : Fin m, ruzsaDistPMF (q i) r ≤
          ∑ i : Fin m, ruzsaDistPMF (q' i) r + ∑ i : Fin m, ruzsaDistPMF (q i) (q' i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h := ruzsaDistPMF_triangle (hq i) (hq' i) hr
        linarith
      have htele_r := htele r hr
      linarith

/-- **Multidistance subgroup approximation (`Proposition \label{thm-main-multi}`)**:
in a torsion-`m` abelian group (`m ≥ 2`), for any tuple `p : Fin m → PMF G` of finitely supported
distributions, there exists a finite subgroup `H ≤ G` with
`∑ i, ruzsaDistPMF (p i) (uniformSubgroupPMF H) ≤ 800000201 * m ^ 3 * multidistPMF p`.
Moreover, for every symmetric set `S` containing `0` and all `(p i).support`, there exists
`ℓ ≤ 6 * (2 + multidistPMF p) ^ (22206 * m ^ 3 * Real.log m)` with `H ⊆ iterSumSet ℓ S`. -/
theorem thm_main_multi {G : Type*} [AddCommGroup G]
    {m : ℕ} (hm : 2 ≤ m) (htors : ∀ g : G, m • g = 0)
    {p : Fin m → PMF G} (hp : ∀ i, IsFinSupp (p i)) :
    ∃ (H : AddSubgroup G) (_ : Finite H),
      ∑ i, ruzsaDistPMF (p i) (uniformSubgroupPMF H) ≤
        (800000201 : ℝ) * (m : ℝ) ^ 3 * multidistPMF p ∧
      ∀ {S : Set G}, (0 : G) ∈ S → (∀ x ∈ S, -x ∈ S) →
        (∀ i, ((p i).support : Set G) ⊆ S) →
        ∃ ℓ : ℕ, (H : Set G) ⊆ iterSumSet ℓ S ∧
          (ℓ : ℝ) ≤ (6 : ℝ) * (2 + multidistPMF p) ^ ((22206 : ℝ) * (m : ℝ) ^ 3 * Real.log m) := by
  have _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let η : ℝ := (1 / 200 : ℝ) / (m : ℝ) ^ 3
  let c₀ : ℝ := (1 / 10000000000 : ℝ)
  let k : ℝ := multidistPMF p
  have hk_nonneg : 0 ≤ k := multidistPMF_nonneg hp
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hη_le1 : η ≤ 1 := by
    dsimp only [η]
    rw [div_le_iff₀ (by positivity)]
    have := eight_le_cast_cube hm
    linarith
  have h1mη_nonneg : 0 ≤ 1 - η := by linarith
  have h2k_pos : 0 < 2 + k := by linarith
  have h2k_ge2 : 2 ≤ 2 + k := by linarith
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog2k_ge : (1 / 2 : ℝ) ≤ Real.log (2 + k) :=
    hlog2_ge.trans (Real.log_le_log (by norm_num) h2k_ge2)
  have hlog2k_nonneg : 0 ≤ Real.log (2 + k) := by linarith
  have hlogm_nonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith)
  let s : ℕ := Nat.ceil (7400 * (m : ℝ) ^ 3 * Real.log (2 + k))
  obtain ⟨t, q, hts, hq, hq_supp, hq_le_k, hdisj, htele⟩ :=
    iter_multidist_reduction hm htors hp s
  -- Verify `multidistPMF q < c₀`
  have hq_small : multidistPMF q < c₀ := by
    rcases hdisj with ⟨_, hpow⟩ | hsmall
    · have hs_ge : 7400 * (m : ℝ) ^ 3 * Real.log (2 + k) ≤ (s : ℝ) := Nat.le_ceil _
      have hsη : 37 * Real.log (2 + k) ≤ (s : ℝ) * η := by
        have hcalc : (7400 * (m : ℝ) ^ 3 * Real.log (2 + k)) * η = 37 * Real.log (2 + k) := by
          dsimp only [η]
          have hm3_ne : (m : ℝ) ^ 3 ≠ 0 := by positivity
          field_simp [hm3_ne]
          ring
        rw [← hcalc]
        exact mul_le_mul_of_nonneg_right hs_ge hη_pos.le
      have hexp_le : (1 - η) ^ s ≤ ((2 + k) ^ 37)⁻¹ := by
        have h1 : 1 - η ≤ Real.exp (-η) := by
          have := Real.add_one_le_exp (-η)
          linarith
        calc (1 - η) ^ s
            ≤ (Real.exp (-η)) ^ s := pow_le_pow_left₀ h1mη_nonneg h1 s
          _ = Real.exp ((s : ℝ) * (-η)) := (Real.exp_nat_mul (-η) s).symm
          _ ≤ Real.exp (-(37 * Real.log (2 + k))) := Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp (37 * Real.log (2 + k)))⁻¹ := Real.exp_neg _
          _ = ((Real.exp (Real.log (2 + k))) ^ 37)⁻¹ := by
              congr 1
              rw [← Real.exp_nat_mul]
              norm_num
          _ = ((2 + k) ^ 37)⁻¹ := by rw [Real.exp_log h2k_pos]
      have hpow_lt : (1 - η) ^ s * k < c₀ := by
        calc (1 - η) ^ s * k
            ≤ ((2 + k) ^ 37)⁻¹ * k := mul_le_mul_of_nonneg_right hexp_le hk_nonneg
          _ < ((2 + k) ^ 37)⁻¹ * (2 + k) :=
              mul_lt_mul_of_pos_left (by linarith) (by positivity)
          _ = ((2 + k) ^ 36)⁻¹ := by
              have hne : 2 + k ≠ 0 := h2k_pos.ne'
              field_simp [hne]
          _ ≤ ((2 : ℝ) ^ 36)⁻¹ := by
              rw [inv_le_inv₀ (by positivity) (by positivity)]
              exact pow_le_pow_left₀ (by norm_num) h2k_ge2 36
          _ < c₀ := by dsimp only [c₀]; norm_num
      exact lt_of_le_of_lt hpow hpow_lt
    · exact hsmall
  -- Apply `multi_vsmall` to `prodFinsetPMF hq`
  let Pq := prodFinsetPMF hq
  have hPq : IsFinSupp Pq := isFinSupp_prodFinsetPMF hq
  have hmd_eq : multidistRV Pq (fun (i : Fin m) (f : Fin m → G) ↦ f i) = multidistPMF q := by
    rw [multidistRV_apply]
    congr 1
    funext i
    exact prodFinsetPMF_map_eval hq i
  obtain ⟨H, hH_fin, hH_dist, hH_supp⟩ :=
    multi_vsmall (by simpa using hm) hPq (fun (i : Fin m) (f : Fin m → G) ↦ f i)
      (by rw [hmd_eq]; exact hq_small)
  -- Convert `ruzsaDistRV` back to `ruzsaDistPMF`
  have hH_dist' : ∑ i : Fin m, ruzsaDistPMF (q i) (uniformSubgroupPMF H) ≤
      800000001 * (m : ℝ) * multidistPMF q := by
    rw [Fintype.card_fin, hmd_eq] at hH_dist
    have heq : ∀ i : Fin m,
        ruzsaDistRV Pq (fun f : Fin m → G ↦ f i) (uniformSubgroupPMF H) (fun h ↦ h) =
          ruzsaDistPMF (q i) (uniformSubgroupPMF H) := fun i ↦ by
      rw [ruzsaDistRV_def, prodFinsetPMF_map_eval hq i]
      change ruzsaDistPMF (q i) ((uniformSubgroupPMF H).map id) = _
      rw [PMF.map_id]
    simpa only [heq] using hH_dist
  -- Distance bound for `p` via telescoping
  have hp_dist : ∑ i : Fin m, ruzsaDistPMF (p i) (uniformSubgroupPMF H) ≤
      (800000201 : ℝ) * (m : ℝ) ^ 3 * k := by
    have hteleH : ∑ i : Fin m, ruzsaDistPMF (p i) (uniformSubgroupPMF H) ≤
        ∑ i : Fin m, ruzsaDistPMF (q i) (uniformSubgroupPMF H) +
          (1 / η) * (k - multidistPMF q) :=
      htele (uniformSubgroupPMF H) (isFinSupp_uniformSubgroupPMF H)
    have hq_nonneg : 0 ≤ multidistPMF q := multidistPMF_nonneg hq
    have hm_le_m3 : (m : ℝ) ≤ (m : ℝ) ^ 3 := cast_le_cast_cube hm
    have hinvη : 1 / η = 200 * (m : ℝ) ^ 3 := by
      dsimp only [η]
      field_simp
    have h1 : 800000001 * (m : ℝ) * multidistPMF q ≤ 800000001 * (m : ℝ) ^ 3 * k := by
      have : (m : ℝ) * multidistPMF q ≤ (m : ℝ) ^ 3 * k :=
        mul_le_mul hm_le_m3 hq_le_k hq_nonneg (by positivity)
      linarith
    have h2 : (1 / η) * (k - multidistPMF q) ≤ 200 * (m : ℝ) ^ 3 * k := by
      rw [hinvη]
      nlinarith
    linarith
  -- Support inclusion and bound on `ℓ = 6 * m ^ (3 * t)`
  have hH_S₀ : (H : Set G) ⊆ iterSumSet (6 * m ^ (3 * t)) (canonicalSymmSupp p) := by
    let St := iterSumSet (m ^ (3 * t)) (canonicalSymmSupp p)
    have h1 := hH_supp
      (zero_mem_iterSumSet (zero_mem_canonicalSymmSupp p) _)
      (fun x hx ↦ iterSumSet_symm (canonicalSymmSupp_symm p) _ hx)
      (fun i f hf ↦ by
        have hfi : f i ∈ (q i).support := by
          rw [PMF.mem_support_iff] at hf ⊢
          rw [prodFinsetPMF_apply] at hf
          intro h0
          exact hf (Finset.prod_eq_zero (Finset.mem_univ i) h0)
        exact hq_supp i hfi)
    exact h1.trans (six_sum_iterSumSet_subset (canonicalSymmSupp p) (m ^ (3 * t)))
  have hℓ_bound : ((6 * m ^ (3 * t) : ℕ) : ℝ) ≤
      (6 : ℝ) * (2 + k) ^ ((22206 : ℝ) * (m : ℝ) ^ 3 * Real.log (m : ℝ)) := by
    have hs_lt : (s : ℝ) < 7400 * (m : ℝ) ^ 3 * Real.log (2 + k) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hone_le : (1 : ℝ) ≤ (m : ℝ) ^ 3 * Real.log (2 + k) := by
      have hm3_ge8 : (8 : ℝ) ≤ (m : ℝ) ^ 3 := eight_le_cast_cube hm
      nlinarith
    have ht_le : (t : ℝ) ≤ 7402 * (m : ℝ) ^ 3 * Real.log (2 + k) := by
      have hts' : (t : ℝ) ≤ (s : ℝ) := by exact_mod_cast hts
      linarith
    have hpow_le : ((m : ℝ) ^ (3 * t)) ≤
        (2 + k) ^ ((22206 : ℝ) * (m : ℝ) ^ 3 * Real.log (m : ℝ)) := by
      rw [Real.rpow_def_of_pos h2k_pos]
      have hlhs : (m : ℝ) ^ (3 * t) = Real.exp ((3 * (t : ℝ)) * Real.log (m : ℝ)) := by
        conv_lhs => rw [← Real.exp_log hm_pos, ← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [hlhs]
      apply Real.exp_le_exp.mpr
      have h3t : 3 * (t : ℝ) ≤ 22206 * (m : ℝ) ^ 3 * Real.log (2 + k) := by linarith
      calc (3 * (t : ℝ)) * Real.log (m : ℝ)
          ≤ (22206 * (m : ℝ) ^ 3 * Real.log (2 + k)) * Real.log (m : ℝ) :=
            mul_le_mul_of_nonneg_right h3t hlogm_nonneg
        _ = Real.log (2 + k) * (22206 * (m : ℝ) ^ 3 * Real.log (m : ℝ)) := by ring
    push_cast
    exact mul_le_mul_of_nonneg_left hpow_le (by norm_num)
  refine ⟨H, hH_fin, hp_dist, fun {S} h0 hS_symm hp_supp ↦ ?_⟩
  refine ⟨6 * m ^ (3 * t), ?_, hℓ_bound⟩
  exact hH_S₀.trans (iterSumSet_mono (canonicalSymmSupp_subset h0 hS_symm hp_supp) _)

end MainArgument

section UnconditionalMainTheorems

/-- **Entropic PFR in Bounded Torsion Abelian Groups (`Theorem \label{main-entropy}`)**:
unconditional proof with explicit uniform absolute constants `C₁, C₂, C₃ > 0` independent of
`G, m, p, q, S`. -/
theorem entropic_pfr_bounded_torsion.{u} :
    ∃ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      ∀ {G : Type u} [AddCommGroup G] {m : ℕ},
        2 ≤ m → (∀ g : G, m • g = 0) →
        ∀ (p q : PMF G), IsFinSupp p → IsFinSupp q →
          ∃ (H : AddSubgroup G) (_ : Finite H),
            ruzsaDistPMF p (uniformSubgroupPMF H) ≤ C₁ * (m : ℝ) ^ 3 * ruzsaDistPMF p q ∧
            ruzsaDistPMF q (uniformSubgroupPMF H) ≤ C₁ * (m : ℝ) ^ 3 * ruzsaDistPMF p q ∧
            ∀ {S : Set G}, (0 : G) ∈ S → (∀ x ∈ S, -x ∈ S) →
              (p.support : Set G) ⊆ S → (q.support : Set G) ⊆ S →
              ∃ ℓ : ℕ, (H : Set G) ⊆ iterSumSet ℓ S ∧
                (ℓ : ℝ) ≤
                  C₂ * (2 + (m : ℝ) * ruzsaDistPMF p q) ^ (C₃ * (m : ℝ) ^ 3 * Real.log m) := by
  refine ⟨1600000403, 6, 44412, by norm_num, by norm_num, by norm_num, ?_⟩
  intro G _ m hm htors p q hp hq
  have _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogm_nonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith)
  have hdpq_nonneg : 0 ≤ ruzsaDistPMF p q := ruzsaDistPMF_nonneg hp hq
  obtain ⟨H, hH_fin, hsum_dist, hH_supp⟩ :=
    thm_main_multi hm htors (p := fun _ : Fin m ↦ p) (fun _ ↦ hp)
  have hmd_le : multidistPMF (fun _ : Fin m ↦ p) ≤ 2 * (m : ℝ) * ruzsaDistPMF p q := by
    have h1 := multidistPMF_const_le (by omega : 1 ≤ m) hp
    have h2 : ruzsaDistPMF p p ≤ 2 * ruzsaDistPMF p q := by
      have := ruzsaDistPMF_self_le_two_mul hq hp
      rwa [ruzsaDistPMF_comm q p] at this
    calc multidistPMF (fun _ : Fin m ↦ p)
        ≤ (m : ℝ) * ruzsaDistPMF p p := h1
      _ ≤ (m : ℝ) * (2 * ruzsaDistPMF p q) := mul_le_mul_of_nonneg_left h2 hm_pos.le
      _ = 2 * (m : ℝ) * ruzsaDistPMF p q := by ring
  have hsum_eq : ∑ _ : Fin m, ruzsaDistPMF p (uniformSubgroupPMF H) =
      (m : ℝ) * ruzsaDistPMF p (uniformSubgroupPMF H) := by
    simp
  have hp_dist : ruzsaDistPMF p (uniformSubgroupPMF H) ≤
      1600000402 * (m : ℝ) ^ 3 * ruzsaDistPMF p q := by
    rw [hsum_eq] at hsum_dist
    have hmul : (m : ℝ) * ruzsaDistPMF p (uniformSubgroupPMF H) ≤
        (m : ℝ) * (1600000402 * (m : ℝ) ^ 3 * ruzsaDistPMF p q) := by
      calc (m : ℝ) * ruzsaDistPMF p (uniformSubgroupPMF H)
          ≤ 800000201 * (m : ℝ) ^ 3 * multidistPMF (fun _ : Fin m ↦ p) := hsum_dist
        _ ≤ 800000201 * (m : ℝ) ^ 3 * (2 * (m : ℝ) * ruzsaDistPMF p q) :=
            mul_le_mul_of_nonneg_left hmd_le (by positivity)
        _ = (m : ℝ) * (1600000402 * (m : ℝ) ^ 3 * ruzsaDistPMF p q) := by ring
    exact le_of_mul_le_mul_left hmul hm_pos
  have hp_dist' : ruzsaDistPMF p (uniformSubgroupPMF H) ≤
      1600000403 * (m : ℝ) ^ 3 * ruzsaDistPMF p q := by
    have : 0 ≤ (m : ℝ) ^ 3 * ruzsaDistPMF p q := by positivity
    linarith
  have hq_dist : ruzsaDistPMF q (uniformSubgroupPMF H) ≤
      1600000403 * (m : ℝ) ^ 3 * ruzsaDistPMF p q := by
    have htri := ruzsaDistPMF_triangle hq hp (isFinSupp_uniformSubgroupPMF H)
    rw [ruzsaDistPMF_comm q p] at htri
    have hm3_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := by
      have := eight_le_cast_cube hm
      linarith
    have h1 : ruzsaDistPMF p q ≤ (m : ℝ) ^ 3 * ruzsaDistPMF p q := by
      have := mul_le_mul_of_nonneg_right hm3_ge1 hdpq_nonneg
      linarith
    linarith
  refine ⟨H, hH_fin, hp_dist', hq_dist, fun {S} h0 hS_symm hpS _ ↦ ?_⟩
  obtain ⟨ℓ, hH_sub, hℓ_le⟩ := hH_supp h0 hS_symm (fun _ ↦ hpS)
  refine ⟨ℓ, hH_sub, ?_⟩
  have hmd_nonneg : 0 ≤ multidistPMF (fun _ : Fin m ↦ p) := multidistPMF_nonneg (fun _ ↦ hp)
  have hbase_le : 2 + multidistPMF (fun _ : Fin m ↦ p) ≤
      (2 + (m : ℝ) * ruzsaDistPMF p q) ^ (2 : ℝ) := by
    have hsq : (2 + (m : ℝ) * ruzsaDistPMF p q) ^ (2 : ℝ) =
        (2 + (m : ℝ) * ruzsaDistPMF p q) ^ (2 : ℕ) := Real.rpow_natCast _ 2
    rw [hsq]
    nlinarith [mul_nonneg hm_pos.le hdpq_nonneg]
  have hpow : (2 + multidistPMF (fun _ : Fin m ↦ p)) ^ ((22206 : ℝ) * (m : ℝ) ^ 3 * Real.log m) ≤
      (2 + (m : ℝ) * ruzsaDistPMF p q) ^ ((44412 : ℝ) * (m : ℝ) ^ 3 * Real.log m) := by
    calc (2 + multidistPMF (fun _ : Fin m ↦ p)) ^ ((22206 : ℝ) * (m : ℝ) ^ 3 * Real.log m)
        ≤ ((2 + (m : ℝ) * ruzsaDistPMF p q) ^ (2 : ℝ)) ^
            ((22206 : ℝ) * (m : ℝ) ^ 3 * Real.log m) :=
          Real.rpow_le_rpow (by linarith) hbase_le (by positivity)
      _ = (2 + (m : ℝ) * ruzsaDistPMF p q) ^
            (2 * ((22206 : ℝ) * (m : ℝ) ^ 3 * Real.log m)) :=
          (Real.rpow_mul (by positivity) _ _).symm
      _ = (2 + (m : ℝ) * ruzsaDistPMF p q) ^ ((44412 : ℝ) * (m : ℝ) ^ 3 * Real.log m) := by
          congr 1; ring
  exact hℓ_le.trans (mul_le_mul_of_nonneg_left hpow (by norm_num))

/-- `EntropicPFRBoundedTorsion.{u}` holds unconditionally with uniform absolute constants. -/
theorem entropicPFRBoundedTorsion_holds.{u} : EntropicPFRBoundedTorsion.{u} :=
  entropic_pfr_bounded_torsion.{u}

/-- **Marton's Conjecture in Bounded Torsion Abelian Groups (`Theorem \label{mainthm}`)**:
unconditional proof with uniform absolute constants `C_cov, C_len, C_len_exp > 0` independent of
`G, m, A, K`. -/
theorem marton_conjecture_bounded_torsion.{u} :
    ∃ C_cov C_len C_len_exp : ℝ, 0 < C_cov ∧ 0 < C_len ∧ 0 < C_len_exp ∧
      ∀ {G : Type u} [AddCommGroup G] [DecidableEq G] {m : ℕ},
        2 ≤ m → (∀ g : G, m • g = 0) →
        ∀ {A : Finset G}, A.Nonempty → ∀ {K : ℝ},
          ((A + A).card : ℝ) ≤ K * A.card →
          ∃ (H : AddSubgroup G) (_ : Finite H) (T : Finset G) (ℓ : ℕ),
            (A : Set G) ⊆ (T : Set G) + (H : Set G) ∧
            (T.card : ℝ) ≤ (2 * K) ^ (C_cov * (m : ℝ) ^ 3) ∧
            Nat.card H ≤ A.card ∧
            (H : Set G) ⊆ iterSumSet ℓ (A : Set G) - iterSumSet ℓ (A : Set G) ∧
            (ℓ : ℝ) ≤
              C_len * (2 + (m : ℝ) * Real.log K) ^ (C_len_exp * (m : ℝ) ^ 3 * Real.log m) := by
  obtain ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, hEnt⟩ := entropic_pfr_bounded_torsion.{u}
  refine ⟨2 + 4 * C₁, C₂, C₃, by linarith, hC₂, hC₃, ?_⟩
  intro G _ _ m hm htors A hA K hdouble
  refine marton_conjecture_of_entropic_constants hm htors hC₁ hC₂ hC₃ ?_ hA hdouble
  intro p q hp hq S h0 hS_symm hpS hqS
  obtain ⟨H, hH_fin, hpH, hqH, hsupp⟩ := hEnt hm htors p q hp hq
  obtain ⟨ℓ, hH_sub, hℓ⟩ := hsupp h0 hS_symm hpS hqS
  exact ⟨H, hH_fin, ℓ, hpH, hqH, hH_sub, hℓ⟩

/-- `CombinatorialPFRBoundedTorsion.{u}` holds unconditionally with uniform absolute constants. -/
theorem combinatorialPFRBoundedTorsion_holds.{u} : CombinatorialPFRBoundedTorsion.{u} := by
  rw [combinatorialPFRBoundedTorsion_def]
  exact combinatorialPFRBoundedTorsion_of_entropic.{u} entropicPFRBoundedTorsion_holds.{u}

/-- **Polynomial Gowers $U^3$ Inverse Theorem in Odd Prime Characteristic
(`Corollary \label{inverse-cor}`)**: unconditional proof with uniform absolute constants
`c_corr, C_exp > 0` independent of `p, n, f, η`. -/
theorem gowers_u3_inverse_odd_prime :
    ∃ (c_corr C_exp : ℝ), 0 < c_corr ∧ 0 < C_exp ∧
      ∀ {p n : ℕ} [Fact (Nat.Prime p)], Odd p →
        ∀ {f : (Fin n → ZMod p) → ℂ}, (∀ x, ‖f x‖ ≤ 1) →
          ∀ {η : ℝ}, 0 < η → η ≤ 1 / 2 → η ≤ AddCommGroup.gowersNorm 3 f →
            ∃ φ : (Fin n → ZMod p) → ZMod p, IsQuadraticPhase φ ∧
              c_corr * η ^ (C_exp * (p : ℝ) ^ 3) ≤
                ‖((Fintype.card (Fin n → ZMod p) : ℂ)⁻¹) *
                  ∑ x : Fin n → ZMod p, f x * (ZMod.stdAddChar (-φ x) : ℂ)‖ := by
  obtain ⟨C_cov, _, _, hC_cov, _, _, hMarton⟩ := marton_conjecture_bounded_torsion.{0}
  refine ⟨((1 / 4096 ^ 2 : ℝ) * (1 / 2 : ℝ)) ^ 17, 1972 + 39610 * C_cov,
    by positivity, by positivity, ?_⟩
  intro p n _ hp f hf η hη0 hηhalf hfU3
  have hp_prime : Nat.Prime p := Fact.out
  have hp_ge2 : 2 ≤ p := hp_prime.two_le
  have htors : ∀ g : (Fin n → ZMod p) × (Fin n → ZMod p), p • g = 0 := by
    intro ⟨a, b⟩
    ext i <;> simp [nsmul_eq_mul]
  refine gowers_u3_inverse_odd_prime_of_cov_bound hp hC_cov (fun A hA K hK ↦ ?_)
    hf hη0 hηhalf hfU3
  obtain ⟨H, _, T, _, hcov, hT, hH, _, _⟩ := hMarton hp_ge2 htors hA hK
  exact ⟨H, T, hcov, hT, hH⟩

/-- Non-degenerate joint-hypothesis witness for `NoMultidistDecrement` on the nontrivial torsion-`3`
group `ZMod 3` with `p i = uniformSubgroupPMF ⊤` and `k = multidistPMF p = 0`. -/
theorem noMultidistDecrement_witness_zmod3 :
    let p : Fin 3 → PMF (ZMod 3) := fun _ ↦ uniformSubgroupPMF (⊤ : AddSubgroup (ZMod 3))
    let η : ℝ := (1 / 200 : ℝ) / (3 : ℝ) ^ 3
    (∀ i, IsFinSupp (p i)) ∧
      ((0 : ZMod 3) ∈ (Set.univ : Set (ZMod 3))) ∧
      (∀ i, ((p i).support : Set (ZMod 3)) ⊆ Set.univ) ∧
      0 < η ∧
      multidistPMF p = 0 ∧
      NoMultidistDecrement p Set.univ η (multidistPMF p) := by
  intro p η
  have hp : ∀ i, IsFinSupp (p i) := fun _ ↦ isFinSupp_uniformSubgroupPMF _
  have hη : 0 < η := by dsimp only [η]; positivity
  have hmd_le : multidistPMF p ≤ 0 := by
    have h1 := multidistPMF_const_le (m := 3) (by decide) (hp 0)
    have h2 : ruzsaDistPMF (uniformSubgroupPMF (⊤ : AddSubgroup (ZMod 3)))
        (uniformSubgroupPMF (⊤ : AddSubgroup (ZMod 3))) = 0 :=
      ruzsaDistPMF_uniformSubgroupPMF_self _
    have h3 : multidistPMF p ≤ (3 : ℝ) * ruzsaDistPMF (p 0) (p 0) := h1
    dsimp only [p] at h3
    linarith
  have hmd_eq : multidistPMF p = 0 := le_antisymm hmd_le (multidistPMF_nonneg hp)
  refine ⟨hp, Set.mem_univ _, fun _ _ _ ↦ Set.mem_univ _, hη, hmd_eq, ?_⟩
  rw [noMultidistDecrement_def, hmd_eq]
  intro p' hp' _
  have hdist : 0 ≤ ∑ i : Fin 3, ruzsaDistPMF (p i) (p' i) :=
    Finset.sum_nonneg fun i _ ↦ ruzsaDistPMF_nonneg (hp i) (hp' i)
  have hmd' : 0 ≤ multidistPMF p' := multidistPMF_nonneg hp'
  have hmul : 0 ≤ η * ∑ i : Fin 3, ruzsaDistPMF (p i) (p' i) := mul_nonneg hη.le hdist
  linarith

end UnconditionalMainTheorems

end Papers.arxiv_2404_02244

end
