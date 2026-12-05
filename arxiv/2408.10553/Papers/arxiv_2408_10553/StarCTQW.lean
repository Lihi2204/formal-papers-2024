module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaoyang Chen, Guanzhong Li, Lvzhou Li,
   "Implementation of Continuous-Time Quantum Walk on Sparse Graph", arXiv:2408.10553,
   https://arxiv.org/abs/2408.10553, DOI: https://doi.org/10.1103/PhysRevA.110.052215. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10553.GraphDecomposition
public import Papers.arxiv_2408_10553.MultiControlled

import CslibFrontier.Computability.Circuit.Quantum.Parallel
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sparse Quantum State Preparation and Star-Graph CTQWs (`arXiv:2408.10553`)

Formalization of Step 3 (Equations (6)–(7), Lemma 5, and Theorem 6) in Zhaoyang Chen,
Guanzhong Li, and Lvzhou Li, *Implementation of Continuous-Time Quantum Walk on Sparse Graph*
(`arXiv:2408.10553`, Section 3).

## Main definitions

- `Papers.arxiv_2408_10553.starUniformState`: the uniform superposition
  `|φ⟩ = |V'|^{-1/2} ∑_{x ∈ V'} |x⟩` on the leaves of a star graph.
- `Papers.arxiv_2408_10553.starEigenvecPlus`, `Papers.arxiv_2408_10553.starEigenvecMinus`:
  the non-zero eigenvectors `|v_±⟩ = (|c⟩ ± |φ⟩) / √2` (Equation (7)).
- `Papers.arxiv_2408_10553.rxGate`: the single-qubit `SU(2)` X-rotation gate `R_x(α)`.

## Main results

- `Papers.arxiv_2408_10553.sparse_state_preparation` (Lemma 5, Gleinig–Hoefler 2021):
  unconditional proof under standard Lean axioms that any `s`-sparse `n`-qubit state is prepared
  from `|0^n⟩` using at most `343 * s * n` elementary (1- and 2-qubit) gates and zero ancillas.
- `Papers.arxiv_2408_10553.starAdjMatrix_mulVec_eigenvecPlus` and
  `Papers.arxiv_2408_10553.starAdjMatrix_mulVec_eigenvecMinus` (Equation (7)): exact eigenvalues
  `± √|V'|` and eigenvectors `|v_±⟩` of a star graph adjacency matrix.
- `Papers.arxiv_2408_10553.ctqw_starForest_eq_prod` (Equation (6)): exact factorization of
  the CTQW on a star forest into a commuting product of star CTQWs.
- `Papers.arxiv_2408_10553.ctqw_on_star` (Theorem 6): exact elementary `(n + 1)`-qubit
  circuit implementing `e^{-i γ S t}` with one ancilla qubit and at most `4500 * |V'| * n`
  elementary gates.
- `Papers.arxiv_2408_10553.ctqw_on_star_forest`: exact elementary `(n + 1)`-qubit circuit for
  an entire star forest reusing the same single ancilla qubit in at most `4500 * 2^n * n` gates.
- `Papers.arxiv_2408_10553.fig3_unguarded_diagram_fails_on_isolated_vertex`: explicit witness
  showing that omitting the ancilla control on `R_x(α)` in Figure 3 fails on isolated vertices.
-/

public section

namespace Papers.arxiv_2408_10553

private lemma ite_pos_eq {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by
  split_ifs
  rfl

private lemma ite_neg_eq {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  split_ifs
  rfl

open Matrix Complex Cslib.Quantum

private lemma ctqwMatrix_eq_exp_prod {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (γ t : ℝ) :
    ctqwMatrix G γ t = NormedSpace.exp ((-Complex.I * ((γ * t : ℝ) : ℂ)) • G.adjMatrix ℂ) := by
  rw [ctqwMatrix_eq_exp_smul, smul_smul]
  congr 2
  push_cast
  ring

private lemma starSimpleGraph_adjMatrix_eq {V : Type*} [DecidableEq V] {c : V} {V' : Finset V}
    (hc : c ∉ V') :
    (starSimpleGraph c V').adjMatrix ℂ = starAdjMatrix c V' := by
  ext u v
  rw [SimpleGraph.adjMatrix_apply, starAdjMatrix_apply hc]
  refine if_congr ?_ rfl rfl
  rw [starSimpleGraph_adj]
  constructor
  · rintro (⟨rfl, hv, _⟩ | ⟨rfl, hu, _⟩)
    · exact Or.inl ⟨rfl, hv⟩
    · exact Or.inr ⟨rfl, hu⟩
  · rintro (⟨rfl, hv⟩ | ⟨rfl, hu⟩)
    · exact Or.inl ⟨rfl, hv, fun h ↦ hc (h ▸ hv)⟩
    · exact Or.inr ⟨rfl, hu, fun h ↦ hc (h ▸ hu)⟩

/-! ### Lemma 5: Sparse Quantum State Preparation (`O(|V| n)` elementary gates, 0 ancillas) -/

section SparseQSP

/-- Global-phase single-qubit gate `z • I₂` for `z * star z = 1`. -/
private noncomputable def scalarGate1 (z : ℂ) (hz : z * star z = 1) : Gate 1 :=
  gate1OfMatrix (z • (1 : Matrix Bool Bool ℂ)) (by
    rw [Matrix.mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, hz, one_smul,
      mul_one])

private lemma placeOne_scalarGate1_eval {n : ℕ} (z : ℂ) (hz : z * star z = 1) (t : Fin n)
    (x : Fin n → Bool) :
    (placeOne (scalarGate1 z hz) t).eval (ket x) = z • ket x := by
  rw [placeOne_eval_ket, Fintype.sum_bool]
  have hmat : ∀ a b : Bool,
      (scalarGate1 z hz).1 (fun _ ↦ a) (fun _ ↦ b) = if a = b then z else 0 := by
    intro a b
    rw [scalarGate1, gate1OfMatrix_apply]
    simp [Matrix.one_apply]
  simp only [hmat]
  cases hxt : x t <;> simp [← hxt]

private lemma cnotList_eval_ket {n : ℕ} (b : Fin n) (diffs : List (Fin n))
    (hnd : diffs.Nodup) (hb : b ∉ diffs) (x : Fin n → Bool) :
    Circuit.eval (diffs.attach.map fun j ↦
      placeCnot b j.1 (fun h ↦ hb (h ▸ j.2))) (ket x) =
      ket (fun j ↦ if x b = true ∧ j ∈ diffs then !x j else x j) := by
  induction diffs generalizing x with
  | nil => simp
  | cons j₀ rest ih =>
    rw [List.nodup_cons] at hnd
    have hbj₀ : b ≠ j₀ := fun h ↦ hb (h ▸ List.mem_cons_self)
    have hbrest : b ∉ rest := fun h ↦ hb (List.mem_cons_of_mem j₀ h)
    have hmap : ((j₀ :: rest).attach.map fun j ↦
        placeCnot b j.1 (fun h ↦ hb (h ▸ j.2))) =
        placeCnot b j₀ hbj₀ ::
          (rest.attach.map fun j ↦ placeCnot b j.1 (fun h ↦ hbrest (h ▸ j.2))) := by
      simp [List.attach_cons]
    rw [hmap, Circuit.eval_cons, placeCnot_eval_ket]
    split_ifs with hxb
    · rw [ih hnd.2 hbrest]
      congr 1
      ext j
      rw [Function.update_of_ne hbj₀, hxb]
      by_cases hjj₀ : j = j₀
      · subst hjj₀; simp [hnd.1]
      · simp [hjj₀]
    · rw [ih hnd.2 hbrest]
      congr 1
      ext j
      simp [hxb]

private lemma cnotList_elementary {n : ℕ} (b : Fin n) (diffs : List (Fin n)) (hb : b ∉ diffs) :
    IsElementaryCircuit (diffs.attach.map fun j ↦
      placeCnot b j.1 (fun h ↦ hb (h ▸ j.2))) := by
  rw [isElementaryCircuit_iff]
  intro g hg
  simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hg
  obtain ⟨j, hj, rfl⟩ := hg
  exact placeCnot_mem_elementary _ _ _

private lemma unprepare_sparse_aux {n : ℕ} (hn : 1 ≤ n) :
    ∀ (s : ℕ) (V : Finset (Fin n → Bool)) (ψ : Qubits n),
      V.card = s + 1 →
      ‖ψ‖ = 1 →
      (∀ x : Fin n → Bool, x ∉ V → ψ.ofLp x = 0) →
      ∃ C : Circuit n, IsElementaryCircuit C ∧ C.length ≤ 343 * (s + 1) * n ∧
        C.eval ψ = ket (fun _ ↦ false) := by
  intro s
  induction s with
  | zero =>
    intro V ψ hcard hnorm hsupp
    obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hcard
    have hψ_eq : ψ = ψ.ofLp z • ket z := by
      conv_lhs => rw [← sum_smul_ket ψ]
      rw [Finset.sum_eq_single z]
      · intro x _ hxz; simp [hsupp x (by simp [hxz])]
      · intro hz; exact absurd (Finset.mem_univ z) hz
    have hc_norm : ‖ψ.ofLp z‖ = 1 := by
      have h1 : ‖ψ.ofLp z • ket z‖ = 1 := hψ_eq ▸ hnorm
      simpa [norm_smul, norm_ket] using h1
    have hc_unit : star (ψ.ofLp z) * star (star (ψ.ofLp z)) = 1 := by
      rw [star_star, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        hc_norm]
      norm_num
    let flips : List (Fin n) := (Finset.univ.filter fun i : Fin n ↦ z i = true).toList
    have hflips_nodup : flips.Nodup := Finset.nodup_toList _
    have hflips_len : flips.length ≤ n := by
      rw [Finset.length_toList]
      exact (Finset.card_le_univ _).trans (by simp)
    let C : Circuit n :=
      flipBitsCircuit flips ++ [placeOne (scalarGate1 (star (ψ.ofLp z)) hc_unit) ⟨0, hn⟩]
    refine ⟨C, isElementaryCircuit_append (isElementaryCircuit_flipBitsCircuit flips)
      (isElementaryCircuit_cons (placeOne_mem_elementary _ _) isElementaryCircuit_nil), ?_, ?_⟩
    · simp only [C, List.length_append, length_flipBitsCircuit, List.length_cons, List.length_nil]
      omega
    · rw [hψ_eq, map_smul]
      simp only [C, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
      rw [flipBitsCircuit_eval_ket flips hflips_nodup z]
      have hzero : (fun j : Fin n ↦ if j ∈ flips then !z j else z j) = (fun _ ↦ false) := by
        ext j
        simp only [flips, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
        cases z j <;> simp
      rw [hzero, placeOne_scalarGate1_eval, smul_smul]
      have hprod : ψ.ofLp z * star (ψ.ofLp z) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm]
        norm_num
      rw [hprod, one_smul]
  | succ s ih =>
    intro V ψ hcard hnorm hsupp
    have htwo : 1 < V.card := by omega
    obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Finset.one_lt_card.mp htwo
    have hex_b : ∃ b : Fin n, x₁ b ≠ x₂ b := by
      by_contra h
      push Not at h
      exact hne (funext h)
    obtain ⟨b, hb_diff⟩ := hex_b
    -- Step 1: ensure bit `b` of `x₁` is `false` (and hence bit `b` of `x₂` is `true`).
    let C₁ : Circuit n := if x₁ b = true then [placeNot b] else []
    have hC₁_elem : IsElementaryCircuit C₁ := by
      unfold C₁; split_ifs
      · exact isElementaryCircuit_cons (placeNot_mem_elementary b) isElementaryCircuit_nil
      · exact isElementaryCircuit_nil
    have hC₁_len : C₁.length ≤ 1 := by unfold C₁; split_ifs <;> simp
    let f₁ : (Fin n → Bool) → (Fin n → Bool) :=
      fun x ↦ if x₁ b = true then Function.update x b (!x b) else x
    have hf₁_inv : Function.Involutive f₁ := by
      intro x; unfold f₁; split_ifs <;> simp [Function.update_idem]
    have hC₁_ket : ∀ x, C₁.eval (ket x) = ket (f₁ x) := by
      intro x; unfold C₁ f₁; split_ifs
      · simp [placeNot_eval_ket]
      · simp
    let ψ₁ : Qubits n := C₁.eval ψ
    let V₁ : Finset (Fin n → Bool) := V.image f₁
    have hV₁_card : V₁.card = s + 2 := by
      rw [Finset.card_image_of_injective _ hf₁_inv.injective, hcard]
    have hψ₁_supp : ∀ y, y ∉ V₁ → ψ₁.ofLp y = 0 := by
      intro y hy
      have hpre : f₁ y ∉ V := fun hm ↦ hy (Finset.mem_image.mpr ⟨f₁ y, hm, hf₁_inv y⟩)
      have hcoord : ψ₁.ofLp y = ψ.ofLp (f₁ y) := by
        rw [show ψ₁ = C₁.eval (∑ x, ψ.ofLp x • ket x) by rw [sum_smul_ket], map_sum]
        simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul, hC₁_ket, ket_apply]
        rw [Finset.sum_eq_single (f₁ y)]
        · simp [hf₁_inv y]
        · intro x _ hxne
          have : y ≠ f₁ x := fun h ↦ hxne (by rw [h, hf₁_inv])
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hcoord, hsupp _ hpre]
    let y₁ := f₁ x₁
    let y₂ := f₁ x₂
    have hy₁_mem : y₁ ∈ V₁ := Finset.mem_image_of_mem f₁ hx₁
    have hy₂_mem : y₂ ∈ V₁ := Finset.mem_image_of_mem f₁ hx₂
    have hy₁_b : y₁ b = false := by
      simp only [y₁, f₁]; cases hx1b : x₁ b <;> simp [hx1b]
    have hy₂_b : y₂ b = true := by
      simp only [y₂, f₁]
      cases hx1b : x₁ b <;> cases hx2b : x₂ b <;> simp_all
    -- Step 2: CNOT from `b` to all `j ≠ b` where `y₁ j ≠ y₂ j`.
    let diffs : List (Fin n) := (Finset.univ.filter fun j : Fin n ↦ j ≠ b ∧ y₁ j ≠ y₂ j).toList
    have hdiffs_nodup : diffs.Nodup := Finset.nodup_toList _
    have hb_not_diffs : b ∉ diffs := by simp [diffs]
    have hdiffs_len : diffs.length ≤ n - 1 := by
      rw [Finset.length_toList]
      have hsub : (Finset.univ.filter fun j : Fin n ↦ j ≠ b ∧ y₁ j ≠ y₂ j) ⊆
          Finset.univ.erase b := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_erase.mpr ⟨hj.1, Finset.mem_univ j⟩
      calc (Finset.univ.filter fun j : Fin n ↦ j ≠ b ∧ y₁ j ≠ y₂ j).card
          ≤ (Finset.univ.erase b).card := Finset.card_le_card hsub
        _ = n - 1 := by simp
    let C₂ : Circuit n := diffs.attach.map fun j ↦ placeCnot b j.1 (fun h ↦ hb_not_diffs (h ▸ j.2))
    have hC₂_elem : IsElementaryCircuit C₂ := cnotList_elementary b diffs hb_not_diffs
    have hC₂_len : C₂.length ≤ n - 1 := by simpa [C₂] using hdiffs_len
    let f₂ : (Fin n → Bool) → (Fin n → Bool) :=
      fun x j ↦ if x b = true ∧ j ∈ diffs then !x j else x j
    have hf₂_inv : Function.Involutive f₂ := by
      intro x; ext j
      have hfb : f₂ x b = x b := by simp [f₂, hb_not_diffs]
      simp only [f₂, hfb]
      split_ifs <;> simp
    have hC₂_ket : ∀ x, C₂.eval (ket x) = ket (f₂ x) :=
      cnotList_eval_ket b diffs hdiffs_nodup hb_not_diffs
    let ψ₂ : Qubits n := C₂.eval ψ₁
    let V₂ : Finset (Fin n → Bool) := V₁.image f₂
    have hV₂_card : V₂.card = s + 2 := by
      rw [Finset.card_image_of_injective _ hf₂_inv.injective, hV₁_card]
    have hψ₂_supp : ∀ y, y ∉ V₂ → ψ₂.ofLp y = 0 := by
      intro y hy
      have hpre : f₂ y ∉ V₁ := fun hm ↦ hy (Finset.mem_image.mpr ⟨f₂ y, hm, hf₂_inv y⟩)
      have hcoord : ψ₂.ofLp y = ψ₁.ofLp (f₂ y) := by
        rw [show ψ₂ = C₂.eval (∑ x, ψ₁.ofLp x • ket x) by rw [sum_smul_ket], map_sum]
        simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul, hC₂_ket, ket_apply]
        rw [Finset.sum_eq_single (f₂ y)]
        · simp [hf₂_inv y]
        · intro x _ hxne
          have : y ≠ f₂ x := fun h ↦ hxne (by rw [h, hf₂_inv])
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hcoord, hψ₁_supp _ hpre]
    let u₀ : Fin n → Bool := y₁
    let u₁ : Fin n → Bool := Function.update y₁ b true
    have hf₂_y₁ : f₂ y₁ = u₀ := by ext j; simp [f₂, u₀, hy₁_b]
    have hf₂_y₂ : f₂ y₂ = u₁ := by
      ext j
      by_cases hjb : j = b
      · subst hjb; simp [f₂, u₁, hb_not_diffs, hy₂_b]
      · simp only [f₂, u₁, hy₂_b, true_and, diffs, Finset.mem_toList, Finset.mem_filter,
          Finset.mem_univ, hjb, ne_eq, not_false_eq_true, Function.update_of_ne hjb]
        by_cases hdiff : y₁ j = y₂ j
        · simp [hdiff]
        · simp only [hdiff, not_false_eq_true, ↓reduceIte]
          cases hy1 : y₁ j <;> cases hy2 : y₂ j <;> simp_all
    have hu₀_mem : u₀ ∈ V₂ := hf₂_y₁ ▸ Finset.mem_image_of_mem f₂ hy₁_mem
    have hu₁_mem : u₁ ∈ V₂ := hf₂_y₂ ▸ Finset.mem_image_of_mem f₂ hy₂_mem
    have hu_ne : u₀ ≠ u₁ := fun h ↦ by
      have := congrFun h b
      simp [u₀, u₁, hy₁_b] at this
    -- Step 3: Merge `u₀` and `u₁` via zero-ancilla `multiCtrlSU2_pattern` on controls `univ.erase
    -- b`.
    let a₀ : ℂ := ψ₂.ofLp u₀
    let a₁ : ℂ := ψ₂.ofLp u₁
    let r : ℝ := Real.sqrt (‖a₀‖ ^ 2 + ‖a₁‖ ^ 2)
    have hmerge : ∃ C₃ : Circuit n, IsElementaryCircuit C₃ ∧ C₃.length ≤ 342 * (n - 1) + 1 ∧
        (∀ y : Fin n → Bool, y ∉ V₂.erase u₁ → (C₃.eval ψ₂).ofLp y = 0) := by
      by_cases hr0 : r = 0
      · have hsq0 : ‖a₀‖ ^ 2 + ‖a₁‖ ^ 2 = 0 := by
          have := Real.sqrt_eq_zero (by positivity : 0 ≤ ‖a₀‖ ^ 2 + ‖a₁‖ ^ 2) |>.mp hr0
          exact this
        have ha₁0 : a₁ = 0 := by
          have : ‖a₁‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖a₀‖, sq_nonneg ‖a₁‖]
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
        refine ⟨[], isElementaryCircuit_nil, by simp, fun y hy ↦ ?_⟩
        rw [Circuit.eval_nil]
        by_cases hyu₁ : y = u₁
        · exact hyu₁ ▸ ha₁0
        · exact hψ₂_supp y (fun hm ↦ hy (Finset.mem_erase.mpr ⟨hyu₁, hm⟩))
      · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
        have hr_sq : r ^ 2 = ‖a₀‖ ^ 2 + ‖a₁‖ ^ 2 := Real.sq_sqrt (by positivity)
        have hrc_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
        have hGnorm : (star a₀ / (r : ℂ)) * star (star a₀ / (r : ℂ)) +
            (-(a₁ / (r : ℂ))) * star (-(a₁ / (r : ℂ))) = 1 := by
          have hr_star : star (r : ℂ) = (r : ℂ) := by simp
          rw [star_div₀, star_neg, star_div₀, hr_star, star_star]
          field_simp [hrc_ne]
          have h0 : star a₀ * a₀ = ((‖a₀‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          have h1 : a₁ * star a₁ = ((‖a₁‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [h0, h1, ← Complex.ofReal_pow, hr_sq, Complex.ofReal_add]
        let G : Gate 1 := su2Gate (star a₀ / (r : ℂ)) (-(a₁ / (r : ℂ))) hGnorm
        obtain ⟨C₃, hC₃_elem, hC₃_len, hC₃_spec⟩ :=
          exists_multiCtrlSU2_pattern (Finset.univ.erase b) u₀ b (Finset.notMem_erase b _) G
            (isSU2_su2Gate _ _ hGnorm)
        have hC₃_len' : C₃.length ≤ 342 * (n - 1) + 1 := by
          simpa using hC₃_len
        refine ⟨C₃, hC₃_elem, hC₃_len', fun y hy ↦ ?_⟩
        -- Evaluate `(C₃.eval ψ₂).ofLp y` by expanding `ψ₂ = ∑ x, ψ₂.ofLp x • ket x`.
        have hpat_iff : ∀ x : Fin n → Bool,
            (∀ c ∈ Finset.univ.erase b, x c = u₀ c) ↔ (x = u₀ ∨ x = u₁) := by
          intro x
          constructor
          · intro h
            cases hxb : x b
            · left; ext j
              by_cases hjb : j = b
              · subst hjb; simp [u₀, hxb, hy₁_b]
              · exact h j (Finset.mem_erase.mpr ⟨hjb, Finset.mem_univ j⟩)
            · right; ext j
              by_cases hjb : j = b
              · subst hjb; simp [u₁, hxb]
              · simp only [u₁, Function.update_of_ne hjb]
                exact h j (Finset.mem_erase.mpr ⟨hjb, Finset.mem_univ j⟩)
          · rintro (rfl | rfl) c hc
            · rfl
            · exact Function.update_of_ne (Finset.mem_erase.mp hc).1 _ _
        have hG_u0 : C₃.eval (ket u₀) =
            (star a₀ / (r : ℂ)) • ket u₀ + (-(a₁ / (r : ℂ))) • ket u₁ := by
          rw [hC₃_spec u₀, ite_pos_eq ((hpat_iff u₀).mpr (Or.inl rfl)), placeOne_eval_ket,
            Fintype.sum_bool]
          have hupd_f : Function.update u₀ b false = u₀ := by
            ext j; by_cases hj : j = b <;> simp [hj, u₀, hy₁_b]
          have hupd_t : Function.update u₀ b true = u₁ := rfl
          have hgf : G.1 (fun _ ↦ false) (fun _ ↦ u₀ b) =
              star a₀ / (r : ℂ) := by
            simp [u₀, hy₁_b, G, su2Gate_apply]
          have hgt : G.1 (fun _ ↦ true) (fun _ ↦ u₀ b) =
              -(a₁ / (r : ℂ)) := by
            simp [u₀, hy₁_b, G, su2Gate_apply]
          rw [hgf, hgt, hupd_f, hupd_t, add_comm]
        have hG_u1 : C₃.eval (ket u₁) =
            (star a₁ / (r : ℂ)) • ket u₀ + (a₀ / (r : ℂ)) • ket u₁ := by
          rw [hC₃_spec u₁, ite_pos_eq ((hpat_iff u₁).mpr (Or.inr rfl)), placeOne_eval_ket,
            Fintype.sum_bool]
          have hupd_f : Function.update u₁ b false = u₀ := by
            ext j; by_cases hj : j = b <;> simp [hj, u₀, u₁, hy₁_b]
          have hupd_t : Function.update u₁ b true = u₁ := by
            ext j; by_cases hj : j = b <;> simp [hj, u₁]
          have hgf : G.1 (fun _ ↦ false) (fun _ ↦ u₁ b) =
              star a₁ / (r : ℂ) := by
            have hr_star : star (r : ℂ) = (r : ℂ) := by simp
            simp [u₁, G, su2Gate_apply, hr_star]
          have hgt : G.1 (fun _ ↦ true) (fun _ ↦ u₁ b) =
              a₀ / (r : ℂ) := by
            have hr_star : star (r : ℂ) = (r : ℂ) := by simp
            simp [u₁, G, su2Gate_apply, hr_star]
          rw [hgf, hgt, hupd_f, hupd_t, add_comm]
        have hψ₂_split : C₃.eval ψ₂ =
            (a₀ • C₃.eval (ket u₀) + a₁ • C₃.eval (ket u₁)) +
              ∑ x ∈ (Finset.univ.erase u₀).erase u₁, ψ₂.ofLp x • ket x := by
          conv_lhs => rw [← sum_smul_ket ψ₂]
          rw [map_sum]
          have hu₁_in : u₁ ∈ Finset.univ.erase u₀ :=
            Finset.mem_erase.mpr ⟨hu_ne.symm, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀),
            ← Finset.add_sum_erase _ _ hu₁_in, ← add_assoc]
          congr 1
          · simp [a₀, a₁]
          · refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hx1 : x ≠ u₁ := (Finset.mem_erase.mp hx).1
            have hx0 : x ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            rw [map_smul, hC₃_spec x, ite_neg_eq (by rw [hpat_iff]; tauto)]
        rw [hψ₂_split, hG_u0, hG_u1]
        by_cases hyu₁ : y = u₁
        · subst hyu₁
          simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
            WithLp.ofLp_sum, Finset.sum_apply, ket_apply, hu_ne.symm, ↓reduceIte, mul_zero,
            mul_one, zero_add]
          have hsum0 : (∑ x ∈ (Finset.univ.erase u₀).erase u₁,
              ψ₂.ofLp x * if u₁ = x then 1 else 0) = 0 := by
            refine Finset.sum_eq_zero fun x hx ↦ ?_
            have hne' : u₁ ≠ x := (Finset.mem_erase.mp hx).1.symm
            simp [hne']
          rw [hsum0, add_zero]
          ring
        · have hy_not_V₂ : y ∉ V₂ := fun hm ↦ hy (Finset.mem_erase.mpr ⟨hyu₁, hm⟩)
          have hyu₀ : y ≠ u₀ := fun h ↦ hy_not_V₂ (h ▸ hu₀_mem)
          simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
            WithLp.ofLp_sum, Finset.sum_apply, ket_apply, hyu₀, hyu₁, ↓reduceIte, mul_zero,
            add_zero, zero_add]
          rw [Finset.sum_eq_single y]
          · simp [hψ₂_supp y hy_not_V₂]
          · intro x _ hxy; simp [hxy.symm]
          · intro hy_mem
            exfalso
            exact hy_mem (Finset.mem_erase.mpr ⟨hyu₁, Finset.mem_erase.mpr ⟨hyu₀,
              Finset.mem_univ y⟩⟩)
    obtain ⟨C₃, hC₃_elem, hC₃_len, hC₃_supp⟩ := hmerge
    have hV₃_card : (V₂.erase u₁).card = s + 1 := by
      rw [Finset.card_erase_of_mem hu₁_mem, hV₂_card]; omega
    have hψ₃_norm : ‖C₃.eval ψ₂‖ = 1 := by
      rw [Circuit.norm_eval, Circuit.norm_eval, Circuit.norm_eval, hnorm]
    obtain ⟨C_rest, hrest_elem, hrest_len, hrest_eval⟩ :=
      ih (V₂.erase u₁) (C₃.eval ψ₂) hV₃_card hψ₃_norm hC₃_supp
    refine ⟨C₁ ++ C₂ ++ C₃ ++ C_rest,
      isElementaryCircuit_append (isElementaryCircuit_append
        (isElementaryCircuit_append hC₁_elem hC₂_elem) hC₃_elem) hrest_elem, ?_, ?_⟩
    · simp only [List.length_append]
      have hstep : C₁.length + C₂.length + C₃.length ≤ 343 * n := by omega
      calc C₁.length + C₂.length + C₃.length + C_rest.length
          ≤ 343 * n + 343 * (s + 1) * n := Nat.add_le_add hstep hrest_len
        _ = 343 * (s + 1 + 1) * n := by ring
    · simp only [Circuit.eval_append, ψ₁, ψ₂] at hrest_eval ⊢
      exact hrest_eval

/-- **Lemma 5 (Sparse Quantum State Preparation, `arXiv:2408.10553`, Section 3;
Gleinig–Hoefler 2021).**
For any `n ≥ 1`, any nonempty subset of basis states `V ⊆ {0, 1}ⁿ`, and any normalized amplitudes
`c : (Fin n → Bool) → ℂ` with `∑ x ∈ V, ‖c x‖ ^ 2 = 1`, there exists an elementary `n`-qubit
quantum circuit `C` (using **zero** ancilla qubits and at most `343 * V.card * n` elementary
1- and 2-qubit gates) mapping `|0ⁿ⟩` to `∑ x ∈ V, c x • |x⟩`. -/
theorem sparse_state_preparation {n : ℕ} (hn : 1 ≤ n) (V : Finset (Fin n → Bool))
    (hV : V.Nonempty) (c : (Fin n → Bool) → ℂ) (hnorm : ∑ x ∈ V, ‖c x‖ ^ 2 = 1) :
    ∃ C : Circuit n, IsElementaryCircuit C ∧ C.length ≤ 343 * V.card * n ∧
      C.eval (ket (fun _ ↦ false)) = ∑ x ∈ V, c x • ket x := by
  let φ : Qubits n := ∑ x ∈ V, c x • ket x
  have hφ_ofLp : ∀ y, φ.ofLp y = if y ∈ V then c y else 0 := by
    intro y
    simp only [φ, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, ket_apply]
    by_cases hy : y ∈ V
    · rw [Finset.sum_eq_single y]
      · simp [hy]
      · intro x _ hxy; simp [hxy.symm]
      · intro h; exact absurd hy h
    · simp only [hy, ↓reduceIte]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hne : y ≠ x := fun h ↦ hy (h ▸ hx)
      simp [hne]
  have hφ_norm : ‖φ‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, EuclideanSpace.norm_sq_eq]
    simp only [hφ_ofLp]
    trans ∑ x : Fin n → Bool, if x ∈ V then ‖c x‖ ^ 2 else 0
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> simp
    · rw [Finset.sum_ite_mem, Finset.univ_inter]
      exact hnorm
  have hφ_supp : ∀ x, x ∉ V → φ.ofLp x = 0 := fun x hx ↦ by simp [hφ_ofLp, hx]
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hV).ne'
  obtain ⟨U, hU_elem, hU_len, hU_eval⟩ := unprepare_sparse_aux hn s V φ hs hφ_norm hφ_supp
  refine ⟨circuitDagger U, isElementaryCircuit_dagger hU_elem, ?_, ?_⟩
  · rw [circuitDagger_length, hs]; exact hU_len
  · rw [← hU_eval, circuitDagger_eval_eval]

end SparseQSP

/-! ### Step 3: Star Spectrum, Eigenvectors, Commuting Factorization (Eqs. 6–7) -/

section StarSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Uniform superposition `|φ⟩ = |V'|^{-1/2} ∑_{x ∈ V'} |x⟩` over the leaf set `V'`. -/
noncomputable def starUniformState (V' : Finset V) : EuclideanSpace ℂ V :=
  ((Real.sqrt V'.card : ℝ)⁻¹ : ℂ) • ∑ x ∈ V', ket x

/-- Positive-eigenvalue eigenvector `|v_+⟩ = (|c⟩ + |φ⟩) / √2` (Equation (7)). -/
noncomputable def starEigenvecPlus (c : V) (V' : Finset V) : EuclideanSpace ℂ V :=
  ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (ket c + starUniformState V')

/-- Negative-eigenvalue eigenvector `|v_-⟩ = (|c⟩ - |φ⟩) / √2` (Equation (7)). -/
noncomputable def starEigenvecMinus (c : V) (V' : Finset V) : EuclideanSpace ℂ V :=
  ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (ket c - starUniformState V')

omit [Fintype V] in
/-- Coordinate evaluation of `starUniformState`. -/
theorem starUniformState_apply (V' : Finset V) (y : V) :
    (starUniformState V').ofLp y =
      if y ∈ V' then ((Real.sqrt V'.card : ℝ)⁻¹ : ℂ) else 0 := by
  simp only [starUniformState, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
    Finset.sum_apply, ket_apply]
  by_cases hy : y ∈ V'
  · rw [Finset.sum_eq_single y]
    · simp [hy]
    · intro x _ hxy; simp [hxy.symm]
    · intro h; exact absurd hy h
  · simp only [hy, ↓reduceIte]
    rw [Finset.sum_eq_zero, mul_zero]
    intro x hx
    have : y ≠ x := fun h ↦ hy (h ▸ hx)
    simp [this]

/-- For nonempty `V'`, `starUniformState V'` is a unit vector. -/
theorem norm_starUniformState {V' : Finset V} (hV' : V'.Nonempty) :
    ‖starUniformState V'‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, EuclideanSpace.norm_sq_eq]
  simp only [starUniformState_apply]
  have hsum : (∑ y : V, ‖if y ∈ V' then ((Real.sqrt V'.card : ℝ)⁻¹ : ℂ) else 0‖ ^ 2) =
      ∑ _ ∈ V', ((Real.sqrt V'.card : ℝ)⁻¹) ^ 2 := by
    trans ∑ y : V, if y ∈ V' then ((Real.sqrt V'.card : ℝ)⁻¹) ^ 2 else 0
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs <;> simp [Complex.norm_real]
    · rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hpos : (V'.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hV').ne'
  field_simp [hpos]

/-- Action of `starAdjMatrix c V'` on `ket c`. -/
theorem starAdjMatrix_mulVec_ket_center {c : V} {V' : Finset V} (hc : c ∉ V')
    (hV' : V'.Nonempty) :
    Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) (starAdjMatrix c V') (ket c) =
      ((Real.sqrt V'.card : ℝ) : ℂ) • starUniformState V' := by
  have hpos : (Real.sqrt V'.card : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr hV'))).ne'
  ext y
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, starUniformState_apply]
  simp only [ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    starAdjMatrix_apply hc]
  by_cases hy : y ∈ V'
  · simp only [hy, and_true, or_true, ↓reduceIte]
    have hne : ((Real.sqrt V'.card : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos
    exact (mul_inv_cancel₀ hne).symm
  · simp [hy, hc]

/-- Action of `starAdjMatrix c V'` on `starUniformState V'`. -/
theorem starAdjMatrix_mulVec_uniformState {c : V} {V' : Finset V} (hc : c ∉ V')
    (hV' : V'.Nonempty) :
    Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) (starAdjMatrix c V') (starUniformState V') =
      ((Real.sqrt V'.card : ℝ) : ℂ) • ket c := by
  have hpos : 0 < (V'.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hV')
  have hsq_ne : ((Real.sqrt V'.card : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
  ext y
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, ket_apply]
  simp only [starUniformState_apply, starAdjMatrix_apply hc]
  by_cases hyc : y = c
  · subst hyc
    simp only [↓reduceIte, mul_one]
    have hsum : (∑ x : V,
        (if (True ∧ x ∈ V') ∨ (x = y ∧ y ∈ V') then (1 : ℂ) else 0) *
          (if x ∈ V' then ((Real.sqrt V'.card : ℝ)⁻¹ : ℂ) else 0)) =
        ∑ _ ∈ V', ((Real.sqrt V'.card : ℝ)⁻¹ : ℂ) := by
      trans (∑ x : V, if x ∈ V' then ((Real.sqrt V'.card : ℝ)⁻¹ : ℂ) else 0)
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx : x ∈ V' <;> simp [hx, hc]
      · rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
    have hsq : ((V'.card : ℝ) : ℂ) =
        ((Real.sqrt V'.card : ℝ) : ℂ) * ((Real.sqrt V'.card : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    rw [show (V'.card : ℂ) = ((V'.card : ℝ) : ℂ) by norm_cast, hsq, mul_assoc,
      mul_inv_cancel₀ hsq_ne, mul_one]
  · simp only [hyc, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : x ∈ V'
    · have hxc : x ≠ c := fun h ↦ hc (h ▸ hx)
      simp [hxc, hx]
    · simp [hx]

/-- **Equation (7) (+):** `|v_+⟩` is an eigenvector of `S` with eigenvalue `+√|V'|`. -/
theorem starAdjMatrix_mulVec_eigenvecPlus {c : V} {V' : Finset V} (hc : c ∉ V')
    (hV' : V'.Nonempty) :
    Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) (starAdjMatrix c V') (starEigenvecPlus c V') =
      ((Real.sqrt V'.card : ℝ) : ℂ) • starEigenvecPlus c V' := by
  simp only [starEigenvecPlus, map_smul, map_add,
    starAdjMatrix_mulVec_ket_center hc hV', starAdjMatrix_mulVec_uniformState hc hV']
  rw [← smul_add, smul_comm, add_comm]

/-- **Equation (7) (-):** `|v_-⟩` is an eigenvector of `S` with eigenvalue `-√|V'|`. -/
theorem starAdjMatrix_mulVec_eigenvecMinus {c : V} {V' : Finset V} (hc : c ∉ V')
    (hV' : V'.Nonempty) :
    Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) (starAdjMatrix c V') (starEigenvecMinus c V') =
      (-((Real.sqrt V'.card : ℝ) : ℂ)) • starEigenvecMinus c V' := by
  simp only [starEigenvecMinus, map_smul, map_sub,
    starAdjMatrix_mulVec_ket_center hc hV', starAdjMatrix_mulVec_uniformState hc hV']
  rw [← smul_sub, smul_comm, neg_smul, ← smul_neg, ← smul_neg, neg_sub]

/-- Any vector orthogonal to `|c⟩` and `|φ⟩` lies in the kernel of `starAdjMatrix c V'`. -/
theorem starAdjMatrix_mulVec_eq_zero_of_ortho {c : V} {V' : Finset V} (hc : c ∉ V')
    (hV' : V'.Nonempty) {ψ : EuclideanSpace ℂ V}
    (h1 : inner ℂ (ket c) ψ = 0) (h2 : inner ℂ (starUniformState V') ψ = 0) :
    Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) (starAdjMatrix c V') ψ = 0 := by
  have hψc : ψ.ofLp c = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single c] at h1
    · simpa [ket_apply] using h1
    · intro i _ hic; simp [ket_apply, hic]
    · intro hc'; exact absurd (Finset.mem_univ c) hc'
  have hψsum : ∑ x ∈ V', ψ.ofLp x = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h2
    simp only [Pi.star_apply, starUniformState_apply] at h2
    have hr_ne : ((Real.sqrt V'.card : ℝ)⁻¹ : ℂ) ≠ 0 := by
      have hpos : (Real.sqrt V'.card : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr hV'))).ne'
      exact inv_ne_zero (Complex.ofReal_ne_zero.mpr hpos)
    have hfactor : (∑ x : V,
      ψ.ofLp x * star (if x ∈ V' then ((Real.sqrt V'.card : ℝ)⁻¹ : ℂ) else 0)) =
        ((Real.sqrt V'.card : ℝ)⁻¹ : ℂ) * ∑ x ∈ V', ψ.ofLp x := by
      rw [Finset.mul_sum]
      trans (∑ x : V, if x ∈ V' then ((Real.sqrt V'.card : ℝ)⁻¹ : ℂ) * ψ.ofLp x else 0)
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx : x ∈ V'
        · simp [hx, mul_comm]
        · simp [hx]
      · rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hfactor] at h2
    exact (mul_eq_zero.mp h2).resolve_left hr_ne
  ext y
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  simp only [starAdjMatrix_apply hc, WithLp.ofLp_zero, Pi.zero_apply]
  by_cases hyc : y = c
  · subst hyc
    trans (∑ x : V, if x ∈ V' then ψ.ofLp x else 0)
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ V' <;> simp [hx, hc]
    · rw [Finset.sum_ite_mem, Finset.univ_inter, hψsum]
  · refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hxc : x = c
    · subst hxc; simp [hψc]
    · simp [hyc, hxc]

open scoped Matrix.Norms.L2Operator in
/-- General eigenvector exponential lemma: if `A v = μ v`, then `exp(A) v = exp(μ) v`. -/
theorem exp_toEuclideanCLM_of_eigenvector {A : Matrix V V ℂ} {v : EuclideanSpace ℂ V} {μ : ℂ}
    (hv : Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) A v = μ • v) :
    Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) (NormedSpace.exp A) v = Complex.exp μ • v := by
  have hpow : ∀ m : ℕ, Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) (A ^ m) v = μ ^ m • v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', map_mul]
      change (Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) A)
          ((Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) (A ^ m)) v) = _
      rw [ih, map_smul, hv, smul_smul, mul_comm, ← pow_succ']
  let evalV : Matrix V V ℂ →L[ℂ] EuclideanSpace ℂ V :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) M v
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
  have htsum : NormedSpace.exp A = ∑' m : ℕ, ((m.factorial : ℂ)⁻¹) • A ^ m := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  have hsumm : Summable (fun m : ℕ ↦ ((m.factorial : ℂ)⁻¹) • A ^ m) := by
    have h := NormedSpace.expSeries_summable (𝕂 := ℂ) A
    simpa [NormedSpace.expSeries_apply_eq] using h
  change evalV (NormedSpace.exp A) = Complex.exp μ • v
  rw [htsum, evalV.map_tsum hsumm]
  have hterm : (fun m : ℕ ↦ evalV (((m.factorial : ℂ)⁻¹) • A ^ m)) =
      fun m : ℕ ↦ (((m.factorial : ℂ)⁻¹) • μ ^ m) • v := by
    funext m
    change Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) (((m.factorial : ℂ)⁻¹) • A ^ m) v = _
    rw [map_smul, smul_apply, hpow m, smul_smul, smul_eq_mul]
  rw [hterm]
  let smulV : ℂ →L[ℂ] EuclideanSpace ℂ V :=
    LinearMap.toContinuousLinearMap
      { toFun := fun c ↦ c • v
        map_add' := fun _ _ ↦ add_smul _ _ _
        map_smul' := fun _ _ ↦ (smul_smul _ _ _).symm }
  have hsumm_c : Summable (fun m : ℕ ↦ ((m.factorial : ℂ)⁻¹) • μ ^ m) :=
    (NormedSpace.expSeries_summable (𝕂 := ℂ) μ).congr fun m ↦
      NormedSpace.expSeries_apply_eq (𝕂 := ℂ) μ m
  have hmap : (∑' m : ℕ, (((m.factorial : ℂ)⁻¹) • μ ^ m) • v) =
      smulV (∑' m : ℕ, ((m.factorial : ℂ)⁻¹) • μ ^ m) :=
    (smulV.map_tsum hsumm_c).symm
  have hexp_μ : (∑' m : ℕ, ((m.factorial : ℂ)⁻¹) • μ ^ m) = Complex.exp μ := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  rw [hmap, hexp_μ]
  rfl

/-- Vertex-disjoint star adjacency matrices have zero product and hence commute. -/
theorem starAdjMatrix_mul_eq_zero_of_disjoint {u₁ u₂ : V} {V₁ V₂ : Finset V}
    (h₁ : u₁ ∉ V₁) (h₂ : u₂ ∉ V₂)
    (hdisj : Disjoint (insert u₁ V₁) (insert u₂ V₂)) :
    starAdjMatrix u₁ V₁ * starAdjMatrix u₂ V₂ = 0 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  rw [starAdjMatrix_apply h₁, starAdjMatrix_apply h₂]
  by_cases hz1 : (x = u₁ ∧ z ∈ V₁) ∨ (z = u₁ ∧ x ∈ V₁)
  · have hz_in1 : z ∈ insert u₁ V₁ := by
      rcases hz1 with ⟨_, hz⟩ | ⟨rfl, _⟩
      · exact Finset.mem_insert_of_mem hz
      · exact Finset.mem_insert_self _ _
    have hz_not2 : z ∉ insert u₂ V₂ := Finset.disjoint_left.mp hdisj hz_in1
    have hnot2 : ¬ ((z = u₂ ∧ y ∈ V₂) ∨ (y = u₂ ∧ z ∈ V₂)) := by
      rintro (⟨rfl, _⟩ | ⟨_, hz⟩)
      · exact hz_not2 (Finset.mem_insert_self _ _)
      · exact hz_not2 (Finset.mem_insert_of_mem hz)
    simp [hnot2]
  · simp [hz1]

/-- **Equation (6):** In any star forest `SF`, all constituent star adjacency matrices commute
pairwise, so `e^{-i γ t A(SF)} = ∏_{u ∈ V} e^{-i γ t S_u}`. -/
theorem ctqw_starForest_eq_prod (SF : StarForestData V) (γ t : ℝ) :
    @ctqwMatrix V _ _ SF.graph SF.decAdj γ t =
      (Finset.univ.toList.map fun u ↦
        ctqwMatrix (starSimpleGraph u (SF.leaves u)) γ t).prod := by
  have hcomm : ∀ u₁ u₂ : V,
      Commute ((-Complex.I * ((γ * t : ℝ) : ℂ)) • starAdjMatrix u₁ (SF.leaves u₁))
        ((-Complex.I * ((γ * t : ℝ) : ℂ)) • starAdjMatrix u₂ (SF.leaves u₂)) := by
    intro u₁ u₂
    by_cases heq : u₁ = u₂
    · subst heq; exact Commute.refl _
    · by_cases h1 : (SF.leaves u₁).Nonempty
      · by_cases h2 : (SF.leaves u₂).Nonempty
        · have hdisj := SF.supports_disjoint heq h1 h2
          have hm1 := starAdjMatrix_mul_eq_zero_of_disjoint (SF.not_mem_leaves u₁)
            (SF.not_mem_leaves u₂) hdisj
          have hm2 := starAdjMatrix_mul_eq_zero_of_disjoint (SF.not_mem_leaves u₂)
            (SF.not_mem_leaves u₁) hdisj.symm
          exact (show Commute (starAdjMatrix u₁ (SF.leaves u₁))
              (starAdjMatrix u₂ (SF.leaves u₂)) by rw [Commute, SemiconjBy, hm1, hm2])
            |>.smul_left _ |>.smul_right _
        · rw [Finset.not_nonempty_iff_eq_empty] at h2
          simp [h2]
      · rw [Finset.not_nonempty_iff_eq_empty] at h1
        simp [h1]
  have hprod_aux : ∀ L : List V,
      NormedSpace.exp ((L.map fun u ↦
        (-Complex.I * ((γ * t : ℝ) : ℂ)) • starAdjMatrix u (SF.leaves u)).sum) =
      (L.map fun u ↦ ctqwMatrix (starSimpleGraph u (SF.leaves u)) γ t).prod := by
    intro L
    induction L with
    | nil => simp [NormedSpace.exp_zero]
    | cons u L ih =>
      simp only [List.map_cons, List.sum_cons, List.prod_cons]
      have hcomm_sum : Commute ((-Complex.I * ((γ * t : ℝ) : ℂ)) • starAdjMatrix u (SF.leaves u))
          ((L.map fun v ↦ (-Complex.I * ((γ * t : ℝ) : ℂ)) • starAdjMatrix v (SF.leaves v)).sum)
            := by
        clear ih
        induction L with
        | nil => simp
        | cons v L' ihL =>
          simp only [List.map_cons, List.sum_cons]
          exact (hcomm u v).add_right ihL
      rw [Matrix.exp_add_of_commute _ _ hcomm_sum, ih,
        ctqwMatrix_eq_exp_prod (starSimpleGraph u (SF.leaves u)) γ t,
        starSimpleGraph_adjMatrix_eq (SF.not_mem_leaves u)]
  have hsum_eq' : (-Complex.I * ((γ * t : ℝ) : ℂ)) •
      @SimpleGraph.adjMatrix ℂ V SF.graph SF.decAdj _ _ =
      (Finset.univ.toList.map fun u ↦
        (-Complex.I * ((γ * t : ℝ) : ℂ)) • starAdjMatrix u (SF.leaves u)).sum := by
    rw [SF.adjMatrix_eq_sum, Finset.smul_sum]
    change _ = (Multiset.map (fun u ↦
        (-Complex.I * ((γ * t : ℝ) : ℂ)) • starAdjMatrix u (SF.leaves u))
      ((Finset.univ : Finset V).toList : Multiset V)).sum
    rw [Finset.coe_toList]
    rfl
  rw [ctqwMatrix_eq_exp_prod, hsum_eq']
  exact hprod_aux Finset.univ.toList

end StarSpectrum

/-! ### Theorem 6: Elementary Quantum Circuit for CTQW on a Star Graph -/

section StarCTQWCircuit

/-- Single-qubit `SU(2)` X-rotation gate `R_x(α) = exp(-i (α/2) X) = [[cos(α/2), -i sin(α/2)],
[-i sin(α/2), cos(α/2)]]`. -/
noncomputable def rxGate (α : ℝ) : Gate 1 :=
  su2Gate (Real.cos (α / 2) : ℂ) (-Complex.I * (Real.sin (α / 2) : ℂ)) (by
    simp only [Complex.star_def, map_mul, map_neg, Complex.conj_I, conj_ofReal, neg_neg]
    have h1 : (Real.cos (α / 2) : ℂ) * (Real.cos (α / 2) : ℂ) +
        -Complex.I * (Real.sin (α / 2) : ℂ) * (Complex.I * (Real.sin (α / 2) : ℂ)) =
        ((Real.cos (α / 2) ^ 2 + Real.sin (α / 2) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring_nf; simp [Complex.I_sq]
    rw [h1, Real.cos_sq_add_sin_sq, Complex.ofReal_one])

/-- `rxGate α` belongs to `SU(2)`. -/
theorem isSU2_rxGate (α : ℝ) : IsSU2 (rxGate α) :=
  isSU2_su2Gate _ _ _

/-- Single-qubit `SU(2)` gate `i X = [[0, i], [i, 0]]`. -/
private noncomputable def iNotGate : Gate 1 :=
  su2Gate 0 Complex.I (by simp)

private lemma isSU2_iNotGate : IsSU2 iNotGate :=
  isSU2_su2Gate _ _ _

/-- Single-qubit phase gate `diag(-i, 1)` on the ancilla qubit. -/
private noncomputable def phaseNegIGate : Gate 1 :=
  gate1OfMatrix
    (Matrix.of fun a b : Bool ↦
      match a, b with
      | false, false => -Complex.I
      | false, true => 0
      | true, false => 0
      | true, true => 1)
    (by
      rw [Matrix.mem_unitaryGroup_iff]
      ext a b
      rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply]
      cases a <;> cases b <;> simp)

private lemma embedCircuit_elementary {n : ℕ} {C : Circuit n} (hC : IsElementaryCircuit C) :
    IsElementaryCircuit (C.mapWires Fin.castSuccEmb) := by
  rw [isElementaryCircuit_iff] at hC ⊢
  intro g hg
  simp only [Circuit.mapWires, List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  exact hC g₀ hg₀

private lemma embedCircuit_free_last {n : ℕ} (C : Circuit n) :
    ∀ g ∈ C.mapWires Fin.castSuccEmb, ∀ i : Fin g.arity, g.wires i ≠ Fin.last n := by
  intro g hg i
  simp only [Circuit.mapWires, List.mem_map] at hg
  obtain ⟨g₀, _, rfl⟩ := hg
  exact Fin.castSucc_ne_last (g₀.wires i)

private lemma embedCircuit_eval_snoc {n : ℕ} (C : Circuit n) (x : Fin n → Bool) (b : Bool) :
    (C.mapWires Fin.castSuccEmb).eval (ket (Fin.snoc x b)) =
      ∑ y : Fin n → Bool, (C.eval (ket x)).ofLp y • ket (Fin.snoc y b) := by
  ext w
  rw [Circuit.eval_ket_apply, Circuit.matrix_mapWires]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    ket_apply, Circuit.eval_ket_apply]
  have hagree : AgreeOff Fin.castSuccEmb w (Fin.snoc x b) ↔ w (Fin.last n) = b := by
    constructor
    · intro h
      have hlast : ∀ i : Fin n, Fin.castSuccEmb i ≠ Fin.last n := fun i ↦ Fin.castSucc_ne_last i
      simpa using h (Fin.last n) hlast
    · intro h j hj
      revert hj
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · intro _; simpa using h
      · intro hj; exact absurd rfl (hj i)
  rw [if_congr hagree rfl rfl]
  have hcomp : ∀ u : Fin (n + 1) → Bool, u ∘ Fin.castSuccEmb = Fin.init u := fun _ ↦ rfl
  have hinit_snoc : Fin.init (Fin.snoc x b : Fin (n + 1) → Bool) = x := by
    ext i; exact Fin.snoc_castSucc (α := fun _ ↦ Bool) b x i
  by_cases hwb : w (Fin.last n) = b
  · simp only [hwb, ↓reduceIte, hcomp, hinit_snoc]
    rw [Finset.sum_eq_single (Fin.init w)]
    · have hw_eq : Fin.snoc (Fin.init w) b = w := by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [hwb]
        · simp [Fin.init]
      rw [hw_eq]; simp
    · intro y _ hyne
      have : w ≠ Fin.snoc y b := fun h ↦ hyne (by rw [h, Fin.init_snoc])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hwb, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have : w ≠ Fin.snoc y b := fun h ↦ hwb (by simpa using congrFun h (Fin.last n))
    simp [this]

/-- **Theorem 6 (CTQW on a Star Graph, `arXiv:2408.10553`, Section 3).**
For `n ≥ 1`, center `c : Fin n → Bool`, leaf subset `V'` with `c ∉ V'`, and real parameters
`γ, t : ℝ`, there exists an elementary `(n + 1)`-qubit quantum circuit `C` (using **one**
ancilla qubit and at most `4500 * V'.card * n` elementary 1- and 2-qubit gates) that cleanly
implements `e^{-i γ S t}` on the ancilla-`|0⟩` subspace (`ImplementsWithAncilla`). -/
theorem ctqw_on_star {n : ℕ} (hn : 1 ≤ n) (c : Fin n → Bool) (V' : Finset (Fin n → Bool))
    (hc : c ∉ V') (γ t : ℝ) :
    ∃ C : Circuit (n + 1), IsElementaryCircuit C ∧ C.length ≤ 4500 * V'.card * n ∧
      ImplementsWithAncilla C
        ⟨ctqwMatrix (starSimpleGraph c V') γ t, ctqwMatrix_mem_unitaryGroup _ _ _⟩ := by
  by_cases hV' : V'.Nonempty
  · -- Nonempty star: construct `U_half` sending `|0^n, 0⟩ ↦ |c, 0⟩` and `|0^n, 1⟩ ↦ |φ, 0⟩`,
    -- conjugate `ctrlo^{\otimes n} R_x(2 γ √|V'| t)` on the ancilla qubit `a = Fin.last n`.
    let a : Fin (n + 1) := Fin.last n
    let zeroN : Fin n → Bool := fun _ ↦ false
    -- Prepare `C₁` on `n` qubits mapping `|0^n⟩ ↦ |c⟩` (length ≤ n).
    let cFlips : List (Fin n) := (Finset.univ.filter fun i : Fin n ↦ c i = true).toList
    have hcFlips_nodup : cFlips.Nodup := Finset.nodup_toList _
    have hcFlips_len : cFlips.length ≤ n := by
      rw [Finset.length_toList]; exact (Finset.card_le_univ _).trans (by simp)
    let C₁_raw : Circuit n := flipBitsCircuit cFlips
    have hC₁_eval : C₁_raw.eval (ket zeroN) = ket c := by
      rw [flipBitsCircuit_eval_ket cFlips hcFlips_nodup zeroN]
      congr 1; ext j
      simp only [cFlips, zeroN, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
      cases c j <;> simp
    obtain ⟨ctrlC₁_pos, hctrlC₁_elem, hctrlC₁_len, hctrlC₁_spec⟩ :=
      exists_controlled_elementary (C₁_raw.mapWires Fin.castSuccEmb)
        (embedCircuit_elementary (isElementaryCircuit_flipBitsCircuit cFlips)) a
        (embedCircuit_free_last C₁_raw)
    -- `C₁` controlled on `a = false`: `[placeNot a] ++ ctrlC₁_pos ++ [placeNot a]`.
    let ctrlC₁ : Circuit (n + 1) := [placeNot a] ++ ctrlC₁_pos ++ [placeNot a]
    have hctrlC₁_elem' : IsElementaryCircuit ctrlC₁ :=
      isElementaryCircuit_append (isElementaryCircuit_append
        (isElementaryCircuit_cons (placeNot_mem_elementary a) isElementaryCircuit_nil)
        hctrlC₁_elem)
        (isElementaryCircuit_cons (placeNot_mem_elementary a) isElementaryCircuit_nil)
    -- Prepare `C₂` on `n` qubits mapping `|0^n⟩ ↦ |φ⟩ = starUniformState V'` via Lemma 5.
    have hunif_norm : ∑ x ∈ V', ‖((Real.sqrt V'.card : ℝ)⁻¹ : ℂ)‖ ^ 2 = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)]
      have hpos : (V'.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hV').ne'
      field_simp [hpos]
    obtain ⟨C₂_raw, hC₂_elem, hC₂_len, hC₂_eval⟩ :=
      sparse_state_preparation hn V' hV' (fun _ ↦ ((Real.sqrt V'.card : ℝ)⁻¹ : ℂ)) hunif_norm
    have hC₂_eq_phi : C₂_raw.eval (ket zeroN) = starUniformState V' := by
      rw [hC₂_eval, starUniformState, Finset.smul_sum]
    obtain ⟨ctrlC₂, hctrlC₂_elem, hctrlC₂_len, hctrlC₂_spec⟩ :=
      exists_controlled_elementary (C₂_raw.mapWires Fin.castSuccEmb)
        (embedCircuit_elementary hC₂_elem) a (embedCircuit_free_last C₂_raw)
    -- Pattern-controlled `i X` on ancilla `a` when working register equals `c`.
    let workCtrls : Finset (Fin (n + 1)) := Finset.univ.erase a
    have ha_not_work : a ∉ workCtrls := Finset.notMem_erase a _
    have hwork_card : workCtrls.card = n := by simp [workCtrls]
    obtain ⟨ctrlIX, hctrlIX_elem, hctrlIX_len, hctrlIX_spec⟩ :=
      exists_multiCtrlSU2_pattern workCtrls (Fin.snoc c false) a ha_not_work iNotGate isSU2_iNotGate
    -- Assemble `U_half`!
    let U_half : Circuit (n + 1) :=
      [placeOne phaseNegIGate a] ++ ctrlC₁ ++ ctrlC₂ ++ ctrlIX ++ [placeNot a]
    have hUhalf_elem : IsElementaryCircuit U_half :=
      isElementaryCircuit_append (isElementaryCircuit_append (isElementaryCircuit_append
        (isElementaryCircuit_append
          (isElementaryCircuit_cons (placeOne_mem_elementary _ _) isElementaryCircuit_nil)
          hctrlC₁_elem') hctrlC₂_elem) hctrlIX_elem)
        (isElementaryCircuit_cons (placeNot_mem_elementary a) isElementaryCircuit_nil)
    -- Middle gate: `ctrlo^{\otimes n} R_x(2 γ √|V'| t)` on ancilla `a`.
    let α : ℝ := 2 * γ * Real.sqrt V'.card * t
    obtain ⟨mid, hmid_elem, hmid_len, hmid_spec⟩ :=
      exists_multiCtrlSU2_pattern workCtrls (fun _ ↦ false) a ha_not_work (rxGate α)
        (isSU2_rxGate α)
    let C_star : Circuit (n + 1) := circuitDagger U_half ++ mid ++ U_half
    have hCstar_elem : IsElementaryCircuit C_star :=
      isElementaryCircuit_append (isElementaryCircuit_append
        (isElementaryCircuit_dagger hUhalf_elem) hmid_elem) hUhalf_elem
    -- Gate count bound:
    have hcard_ge : 1 ≤ V'.card := Finset.card_pos.mpr hV'
    have hCstar_len : C_star.length ≤ 4500 * V'.card * n := by
      have h1 : (C₁_raw.mapWires Fin.castSuccEmb).length ≤ n := by
        simpa [C₁_raw, Circuit.mapWires] using hcFlips_len
      have h2 : (C₂_raw.mapWires Fin.castSuccEmb).length ≤ 343 * (V'.card * n) := by
        simpa [Circuit.mapWires, mul_assoc] using hC₂_len
      have hU_len : U_half.length ≤ 2067 * (V'.card * n) := by
        simp only [U_half, ctrlC₁, List.length_append, List.length_cons, List.length_nil]
        rw [hwork_card] at hctrlIX_len
        have hmul : n ≤ V'.card * n := Nat.le_mul_of_pos_left n hcard_ge
        omega
      simp only [C_star, List.length_append, circuitDagger_length]
      rw [hwork_card] at hmid_len
      rw [mul_assoc 4500]
      have hmul : n ≤ V'.card * n := Nat.le_mul_of_pos_left n hcard_ge
      omega
    -- Verify `U_half` action on `|0^n, 0⟩` and `|0^n, 1⟩`!
    have hwork_eq_iff : ∀ (w : Fin (n + 1) → Bool) (u : Fin n → Bool),
        (∀ i ∈ workCtrls, w i = (Fin.snoc u false : Fin (n + 1) → Bool) i) ↔ Fin.init w = u := by
      intro w u
      constructor
      · intro h; ext j
        have hj : j.castSucc ∈ workCtrls :=
          Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last j, Finset.mem_univ _⟩
        simpa [Fin.init] using h j.castSucc hj
      · intro h i hi
        have hne : i ≠ Fin.last n := (Finset.mem_erase.mp hi).1
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
        simpa [Fin.init] using congrFun h j
    have hphase_false : ∀ u : Fin n → Bool,
        (placeOne phaseNegIGate a).eval (ket (Fin.snoc u false)) =
          (-Complex.I) • ket (Fin.snoc u false) := by
      intro u
      rw [placeOne_eval_ket, Fintype.sum_bool]
      have hupd_f : Function.update (Fin.snoc u false : Fin (n + 1) → Bool) a false =
          (Fin.snoc u false : Fin (n + 1) → Bool) := by
        ext i; refine Fin.lastCases (by simp [a]) (fun j ↦ by simp [a]) i
      have hf : phaseNegIGate.1
          (fun _ ↦ false) (fun _ ↦ (Fin.snoc u false : Fin (n + 1) → Bool) a) = -Complex.I := by
        simp [a, phaseNegIGate, gate1OfMatrix_apply]
      have ht : phaseNegIGate.1
          (fun _ ↦ true) (fun _ ↦ (Fin.snoc u false : Fin (n + 1) → Bool) a) = 0 := by
        simp [a, phaseNegIGate, gate1OfMatrix_apply]
      rw [hf, ht, hupd_f, zero_smul, zero_add]
    have hphase_true : ∀ u : Fin n → Bool,
        (placeOne phaseNegIGate a).eval (ket (Fin.snoc u true)) = ket (Fin.snoc u true) := by
      intro u
      rw [placeOne_eval_ket, Fintype.sum_bool]
      have hupd_t : Function.update (Fin.snoc u true : Fin (n + 1) → Bool) a true =
          (Fin.snoc u true : Fin (n + 1) → Bool) := by
        ext i; refine Fin.lastCases (by simp [a]) (fun j ↦ by simp [a]) i
      have hf : phaseNegIGate.1
          (fun _ ↦ false) (fun _ ↦ (Fin.snoc u true : Fin (n + 1) → Bool) a) = 0 := by
        simp [a, phaseNegIGate, gate1OfMatrix_apply]
      have ht : phaseNegIGate.1
          (fun _ ↦ true) (fun _ ↦ (Fin.snoc u true : Fin (n + 1) → Bool) a) = 1 := by
        simp [a, phaseNegIGate, gate1OfMatrix_apply]
      rw [hf, ht, hupd_t, zero_smul, add_zero, one_smul]
    have hupd_snoc : ∀ (u : Fin n → Bool) (b b' : Bool),
        Function.update (Fin.snoc u b : Fin (n + 1) → Bool) a b' =
          (Fin.snoc u b' : Fin (n + 1) → Bool) := by
      intro u b b'; ext i
      refine Fin.lastCases (by simp [a]) (fun j ↦ by simp [a]) i
    have hsnoc_a : ∀ (u : Fin n → Bool) (b : Bool),
        (Fin.snoc u b : Fin (n + 1) → Bool) a = b := fun u b ↦ by simp [a]
    have hUhalf_zero : U_half.eval (ket (Fin.snoc zeroN false)) =
        appendZeroAncilla (ket c) := by
      simp only [U_half, ctrlC₁, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
      rw [hphase_false, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
        placeNot_eval_ket, hupd_snoc, hsnoc_a, Bool.not_false, hctrlC₁_spec,
        ite_pos_eq (by simp [a]), embedCircuit_eval_snoc, hC₁_eval]
      have hsum_c : (∑ y : Fin n → Bool, (ket c).ofLp y • ket (Fin.snoc y true)) =
          ket (Fin.snoc c true : Fin (n + 1) → Bool) := by
        rw [Finset.sum_eq_single c]
        · simp [ket_apply]
        · intro y _ hyc; simp [ket_apply, hyc]
        · intro h; exact absurd (Finset.mem_univ c) h
      rw [hsum_c, placeNot_eval_ket, hupd_snoc, hsnoc_a, Bool.not_true, hctrlC₂_spec,
        ite_neg_eq (by simp [a]), hctrlIX_spec,
        ite_pos_eq ((hwork_eq_iff (Fin.snoc c false) c).mpr
          (by ext i; exact Fin.snoc_castSucc (α := fun _ ↦ Bool) false c i)),
        placeOne_eval_ket, Fintype.sum_bool]
      have hf : iNotGate.1
          (fun _ ↦ false) (fun _ ↦ (Fin.snoc c false : Fin (n + 1) → Bool) a) = 0 := by
        simp [a, iNotGate, su2Gate_apply]
      have ht : iNotGate.1
          (fun _ ↦ true) (fun _ ↦ (Fin.snoc c false : Fin (n + 1) → Bool) a) = Complex.I := by
        simp [a, iNotGate, su2Gate_apply]
      rw [hf, ht, zero_smul, add_zero, hupd_snoc, map_smul, placeNot_eval_ket, hupd_snoc,
        hsnoc_a, Bool.not_true, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul,
        appendZeroAncilla_ket]
    have hUhalf_one : U_half.eval (ket (Fin.snoc zeroN true)) =
        appendZeroAncilla (starUniformState V') := by
      simp only [U_half, ctrlC₁, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
      rw [hphase_true, placeNot_eval_ket, hupd_snoc, hsnoc_a, Bool.not_true, hctrlC₁_spec,
        ite_neg_eq (by simp [a]), placeNot_eval_ket, hupd_snoc, hsnoc_a, Bool.not_false,
        hctrlC₂_spec, ite_pos_eq (by simp [a]), embedCircuit_eval_snoc, hC₂_eq_phi]
      rw [map_sum, map_sum]
      conv_rhs => rw [← sum_smul_ket (starUniformState V')]
      rw [map_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [map_smul, map_smul, map_smul, appendZeroAncilla_ket]
      by_cases hy : y ∈ V'
      · have hyc : y ≠ c := fun h ↦ hc (h ▸ hy)
        have hinit_y : Fin.init (Fin.snoc y true : Fin (n + 1) → Bool) = y := by
          ext i; exact Fin.snoc_castSucc (α := fun _ ↦ Bool) true y i
        rw [hctrlIX_spec, ite_neg_eq (by rw [hwork_eq_iff, hinit_y]; exact hyc),
          placeNot_eval_ket, hupd_snoc, hsnoc_a, Bool.not_true]
      · simp [starUniformState_apply, hy]
    -- Verify `mid` action on `|0^n, 0⟩ ± |0^n, 1⟩` and on states orthogonal to both!
    have hmid_zero : mid.eval (ket (Fin.snoc zeroN false)) =
        (Real.cos (α / 2) : ℂ) • ket (Fin.snoc zeroN false) +
          (-Complex.I * (Real.sin (α / 2) : ℂ)) • ket (Fin.snoc zeroN true) := by
      have hcond : ∀ i ∈ workCtrls, (Fin.snoc zeroN false : Fin (n + 1) → Bool) i = false := by
        intro i hi
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (Finset.mem_erase.mp hi).1
        simp [zeroN]
      rw [hmid_spec, ite_pos_eq hcond, placeOne_eval_ket, Fintype.sum_bool, hupd_snoc, hupd_snoc]
      have hf : (rxGate α).1
          (fun _ ↦ false) (fun _ ↦ (Fin.snoc zeroN false : Fin (n + 1) → Bool) a) =
          (Real.cos (α / 2) : ℂ) := by
        simp [a, rxGate, su2Gate_apply]
      have ht : (rxGate α).1
          (fun _ ↦ true) (fun _ ↦ (Fin.snoc zeroN false : Fin (n + 1) → Bool) a) =
          -Complex.I * (Real.sin (α / 2) : ℂ) := by
        simp [a, rxGate, su2Gate_apply]
      rw [hf, ht]
      exact add_comm _ _
    have hmid_one : mid.eval (ket (Fin.snoc zeroN true)) =
        (-Complex.I * (Real.sin (α / 2) : ℂ)) • ket (Fin.snoc zeroN false) +
          (Real.cos (α / 2) : ℂ) • ket (Fin.snoc zeroN true) := by
      have hcond : ∀ i ∈ workCtrls, (Fin.snoc zeroN true : Fin (n + 1) → Bool) i = false := by
        intro i hi
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (Finset.mem_erase.mp hi).1
        simp [zeroN]
      rw [hmid_spec, ite_pos_eq hcond, placeOne_eval_ket, Fintype.sum_bool, hupd_snoc, hupd_snoc]
      have hf : (rxGate α).1
          (fun _ ↦ false) (fun _ ↦ (Fin.snoc zeroN true : Fin (n + 1) → Bool) a) =
          -Complex.I * (Real.sin (α / 2) : ℂ) := by
        simp only [hsnoc_a, rxGate, su2Gate_apply, star_mul', star_neg, Complex.star_def,
          Complex.conj_I, conj_ofReal, neg_neg]
        ring
      have ht : (rxGate α).1
          (fun _ ↦ true) (fun _ ↦ (Fin.snoc zeroN true : Fin (n + 1) → Bool) a) =
          (Real.cos (α / 2) : ℂ) := by
        simp only [hsnoc_a, rxGate, su2Gate_apply, Complex.star_def, conj_ofReal]
      rw [hf, ht]
      exact add_comm _ _
    have hCstar_plus : C_star.eval (appendZeroAncilla (starEigenvecPlus c V')) =
        Complex.exp (-Complex.I * ((γ * t : ℝ) : ℂ) * ((Real.sqrt V'.card : ℝ) : ℂ)) •
          appendZeroAncilla (starEigenvecPlus c V') := by
      have hpre : U_half.eval (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
          (ket (Fin.snoc zeroN false) + ket (Fin.snoc zeroN true))) =
          appendZeroAncilla (starEigenvecPlus c V') := by
        simp only [starEigenvecPlus, map_smul, map_add, hUhalf_zero, hUhalf_one]
      have hα2 : -Complex.I * ((γ * t : ℝ) : ℂ) * ((Real.sqrt V'.card : ℝ) : ℂ) =
          -((α / 2 : ℝ) : ℂ) * Complex.I := by
        simp only [α]; push_cast; ring
      have hexp_eq : Complex.exp (-Complex.I * ((γ * t : ℝ) : ℂ) * ((Real.sqrt V'.card : ℝ) : ℂ)) =
          (Real.cos (α / 2) : ℂ) + (-Complex.I * (Real.sin (α / 2) : ℂ)) := by
        rw [hα2, ← Complex.ofReal_neg, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
          Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]
        ring
      simp only [C_star, Circuit.eval_append]
      rw [← hpre, circuitDagger_eval_eval, map_smul, map_add, hmid_zero, hmid_one]
      have hcomb : ((Real.cos (α / 2) : ℂ) • ket (Fin.snoc zeroN false) +
            (-Complex.I * (Real.sin (α / 2) : ℂ)) • ket (Fin.snoc zeroN true)) +
          ((-Complex.I * (Real.sin (α / 2) : ℂ)) • ket (Fin.snoc zeroN false) +
            (Real.cos (α / 2) : ℂ) • ket (Fin.snoc zeroN true)) =
          ((Real.cos (α / 2) : ℂ) + (-Complex.I * (Real.sin (α / 2) : ℂ))) •
            (ket (Fin.snoc zeroN false) + ket (Fin.snoc zeroN true : Fin (n + 1) → Bool)) := by
        module
      rw [hcomb, smul_comm, map_smul, ← hexp_eq, hpre]
    have hCstar_minus : C_star.eval (appendZeroAncilla (starEigenvecMinus c V')) =
        Complex.exp (Complex.I * ((γ * t : ℝ) : ℂ) * ((Real.sqrt V'.card : ℝ) : ℂ)) •
          appendZeroAncilla (starEigenvecMinus c V') := by
      have hpre : U_half.eval (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
          (ket (Fin.snoc zeroN false) - ket (Fin.snoc zeroN true))) =
          appendZeroAncilla (starEigenvecMinus c V') := by
        simp only [starEigenvecMinus, map_smul, map_sub, hUhalf_zero, hUhalf_one]
      have hα2 : Complex.I * ((γ * t : ℝ) : ℂ) * ((Real.sqrt V'.card : ℝ) : ℂ) =
          ((α / 2 : ℝ) : ℂ) * Complex.I := by
        simp only [α]; push_cast; ring
      have hexp_eq : Complex.exp (Complex.I * ((γ * t : ℝ) : ℂ) * ((Real.sqrt V'.card : ℝ) : ℂ)) =
          (Real.cos (α / 2) : ℂ) - (-Complex.I * (Real.sin (α / 2) : ℂ)) := by
        rw [hα2, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
        ring
      simp only [C_star, Circuit.eval_append]
      rw [← hpre, circuitDagger_eval_eval, map_smul, map_sub, hmid_zero, hmid_one]
      have hcomb : ((Real.cos (α / 2) : ℂ) • ket (Fin.snoc zeroN false) +
            (-Complex.I * (Real.sin (α / 2) : ℂ)) • ket (Fin.snoc zeroN true)) -
          ((-Complex.I * (Real.sin (α / 2) : ℂ)) • ket (Fin.snoc zeroN false) +
            (Real.cos (α / 2) : ℂ) • ket (Fin.snoc zeroN true)) =
          ((Real.cos (α / 2) : ℂ) - (-Complex.I * (Real.sin (α / 2) : ℂ))) •
            (ket (Fin.snoc zeroN false) - ket (Fin.snoc zeroN true : Fin (n + 1) → Bool)) := by
        module
      rw [hcomb, smul_comm, map_smul, ← hexp_eq, hpre]
    have hCstar_ortho : ∀ ψ : Qubits n,
        inner ℂ (ket c) ψ = 0 → inner ℂ (starUniformState V') ψ = 0 →
        C_star.eval (appendZeroAncilla ψ) = appendZeroAncilla ψ := by
      intro ψ h1 h2
      let ξ := (circuitDagger U_half).eval (appendZeroAncilla ψ)
      have hξ0 : ξ.ofLp (Fin.snoc zeroN false) = 0 := by
        have hinner : inner ℂ (ket (Fin.snoc zeroN false : Fin (n + 1) → Bool)) ξ = 0 := by
          calc inner ℂ (ket (Fin.snoc zeroN false : Fin (n + 1) → Bool)) ξ
              = inner ℂ (U_half.eval (ket (Fin.snoc zeroN false))) (U_half.eval ξ) :=
                (U_half.eval.inner_map_map _ _).symm
            _ = inner ℂ (appendZeroAncilla (ket c)) (appendZeroAncilla ψ) := by
                rw [hUhalf_zero]; simp only [ξ, eval_circuitDagger_eval]
            _ = inner ℂ (ket c) ψ := appendZeroAncilla.inner_map_map _ _
            _ = 0 := h1
        rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
        simpa [dotProduct, ket_apply] using hinner
      have hξ1 : ξ.ofLp (Fin.snoc zeroN true) = 0 := by
        have hinner : inner ℂ (ket (Fin.snoc zeroN true : Fin (n + 1) → Bool)) ξ = 0 := by
          calc inner ℂ (ket (Fin.snoc zeroN true : Fin (n + 1) → Bool)) ξ
              = inner ℂ (U_half.eval (ket (Fin.snoc zeroN true))) (U_half.eval ξ) :=
                (U_half.eval.inner_map_map _ _).symm
            _ = inner ℂ (appendZeroAncilla (starUniformState V')) (appendZeroAncilla ψ) := by
                rw [hUhalf_one]; simp only [ξ, eval_circuitDagger_eval]
            _ = inner ℂ (starUniformState V') ψ := appendZeroAncilla.inner_map_map _ _
            _ = 0 := h2
        rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
        simpa [dotProduct, ket_apply] using hinner
      have hmid_ξ : mid.eval ξ = ξ := by
        rw [← sum_smul_ket ξ, map_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [map_smul, hmid_spec w]
        by_cases hcond : ∀ i ∈ workCtrls, w i = false
        · have hw_init : Fin.init w = zeroN := by
            ext j
            exact hcond j.castSucc (Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last j,
              Finset.mem_univ _⟩)
          have hw_snoc : w = Fin.snoc zeroN (w a) := by
            ext i
            refine Fin.lastCases (by simp [a]) (fun j ↦ ?_) i
            simpa [Fin.init] using congrFun hw_init j
          rw [hw_snoc]
          cases hwa : w a
          · simp [hξ0]
          · simp [hξ1]
        · simp [hcond]
      simp only [C_star, Circuit.eval_append]
      change U_half.eval (mid.eval ξ) = appendZeroAncilla ψ
      rw [hmid_ξ, eval_circuitDagger_eval]
    -- Now prove `ImplementsWithAncilla` for ALL `ψ : Qubits n` by orthogonal decomposition!
    refine ⟨C_star, hCstar_elem, hCstar_len, ?_⟩
    rw [implementsWithAncilla_iff]
    intro ψ
    have hc_phi_ortho : inner ℂ (ket c) (starUniformState V') = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, ket_apply, starUniformState_apply, hc]
    have hphi_c_ortho : inner ℂ (starUniformState V') (ket c) = 0 := by
      rw [← inner_conj_symm, hc_phi_ortho, map_zero]
    let αc : ℂ := inner ℂ (ket c) ψ
    let αφ : ℂ := inner ℂ (starUniformState V') ψ
    let ψ_perp : Qubits n := ψ - αc • ket c - αφ • starUniformState V'
    have hperp1 : inner ℂ (ket c) ψ_perp = 0 := by
      simp only [ψ_perp, inner_sub_right, inner_smul_right, hc_phi_ortho, mul_zero, sub_zero,
        inner_self_eq_norm_sq_to_K, norm_ket, αc]
      norm_num
    have hperp2 : inner ℂ (starUniformState V') ψ_perp = 0 := by
      simp only [ψ_perp, inner_sub_right, inner_smul_right, hphi_c_ortho, mul_zero, sub_zero,
        inner_self_eq_norm_sq_to_K, norm_starUniformState hV', αφ]
      norm_num
    have hdecomp : ψ =
        (((Real.sqrt 2 : ℝ) / 2 : ℂ) * (αc + αφ)) • starEigenvecPlus c V' +
        (((Real.sqrt 2 : ℝ) / 2 : ℂ) * (αc - αφ)) • starEigenvecMinus c V' + ψ_perp := by
      have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = 1 :=
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne')
      have hcoeff : ((Real.sqrt 2 : ℝ) / 2 : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (1 / 2 : ℂ) := by
        calc ((Real.sqrt 2 : ℝ) / 2 : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
            = (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) / 2 := by ring
          _ = 1 / 2 := by rw [hsq2]
      have hcomb : (((Real.sqrt 2 : ℝ) / 2 : ℂ) * (αc + αφ)) • starEigenvecPlus c V' +
          (((Real.sqrt 2 : ℝ) / 2 : ℂ) * (αc - αφ)) • starEigenvecMinus c V' =
          αc • ket c + αφ • starUniformState V' := by
        simp only [starEigenvecPlus, starEigenvecMinus, smul_smul]
        rw [show ((Real.sqrt 2 : ℝ) / 2 : ℂ) * (αc + αφ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) =
            (1 / 2 : ℂ) * (αc + αφ) by rw [mul_right_comm, hcoeff]]
        rw [show ((Real.sqrt 2 : ℝ) / 2 : ℂ) * (αc - αφ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) =
            (1 / 2 : ℂ) * (αc - αφ) by rw [mul_right_comm, hcoeff]]
        have h1 : (1 / 2 : ℂ) * (αc + αφ) + (1 / 2 : ℂ) * (αc - αφ) = αc := by ring
        have h2 : (1 / 2 : ℂ) * (αc + αφ) - (1 / 2 : ℂ) * (αc - αφ) = αφ := by ring
        rw [← h1, ← h2]
        module
      rw [hcomb]
      simp only [ψ_perp]; abel
    -- Compare action of `C_star` and `exp(-i γ t S)` on the 3 components!
    have hexp_plus : unitaryEquiv
        ⟨ctqwMatrix (starSimpleGraph c V') γ t, ctqwMatrix_mem_unitaryGroup _ _ _⟩
        (starEigenvecPlus c V') =
        Complex.exp (-Complex.I * ((γ * t : ℝ) : ℂ) * ((Real.sqrt V'.card : ℝ) : ℂ)) •
          starEigenvecPlus c V' := by
      have heig : Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
          ((-Complex.I * ((γ * t : ℝ) : ℂ)) • starAdjMatrix c V') (starEigenvecPlus c V') =
          (-Complex.I * ((γ * t : ℝ) : ℂ) * ((Real.sqrt V'.card : ℝ) : ℂ)) •
            starEigenvecPlus c V' := by
        rw [map_smul, smul_apply, starAdjMatrix_mulVec_eigenvecPlus hc hV', smul_smul]
      change Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
        (ctqwMatrix (starSimpleGraph c V') γ t) (starEigenvecPlus c V') = _
      rw [ctqwMatrix_eq_exp_prod, starSimpleGraph_adjMatrix_eq hc]
      exact exp_toEuclideanCLM_of_eigenvector heig
    have hexp_minus : unitaryEquiv
        ⟨ctqwMatrix (starSimpleGraph c V') γ t, ctqwMatrix_mem_unitaryGroup _ _ _⟩
        (starEigenvecMinus c V') =
        Complex.exp (Complex.I * ((γ * t : ℝ) : ℂ) * ((Real.sqrt V'.card : ℝ) : ℂ)) •
          starEigenvecMinus c V' := by
      have heig : Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
          ((-Complex.I * ((γ * t : ℝ) : ℂ)) • starAdjMatrix c V') (starEigenvecMinus c V') =
          (Complex.I * ((γ * t : ℝ) : ℂ) * ((Real.sqrt V'.card : ℝ) : ℂ)) •
            starEigenvecMinus c V' := by
        rw [map_smul, smul_apply, starAdjMatrix_mulVec_eigenvecMinus hc hV', smul_smul]
        congr 1; ring
      change Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
        (ctqwMatrix (starSimpleGraph c V') γ t) (starEigenvecMinus c V') = _
      rw [ctqwMatrix_eq_exp_prod, starSimpleGraph_adjMatrix_eq hc]
      exact exp_toEuclideanCLM_of_eigenvector heig
    have hexp_perp : unitaryEquiv
        ⟨ctqwMatrix (starSimpleGraph c V') γ t, ctqwMatrix_mem_unitaryGroup _ _ _⟩ ψ_perp =
        ψ_perp := by
      have heig : Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
          ((-Complex.I * ((γ * t : ℝ) : ℂ)) • starAdjMatrix c V') ψ_perp = (0 : ℂ) • ψ_perp := by
        rw [map_smul, smul_apply,
          starAdjMatrix_mulVec_eq_zero_of_ortho hc hV' hperp1 hperp2, smul_zero, zero_smul]
      change Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
        (ctqwMatrix (starSimpleGraph c V') γ t) ψ_perp = _
      rw [ctqwMatrix_eq_exp_prod, starSimpleGraph_adjMatrix_eq hc]
      simpa using exp_toEuclideanCLM_of_eigenvector heig
    conv_lhs => rw [hdecomp]
    conv_rhs => rw [hdecomp]
    simp only [map_add, map_smul, hCstar_plus, hCstar_minus, hCstar_ortho ψ_perp hperp1 hperp2,
      hexp_plus, hexp_minus, hexp_perp]
  · -- Empty star `V' = ∅`: `S = 0`, `exp(0) = 1`, implemented by the empty circuit `[]`!
    rw [Finset.not_nonempty_iff_eq_empty] at hV'
    subst hV'
    refine ⟨[], isElementaryCircuit_nil, by simp, ?_⟩
    have h1 : (⟨ctqwMatrix (starSimpleGraph c ∅) γ t, ctqwMatrix_mem_unitaryGroup _ _ _⟩ :
        Matrix.unitaryGroup (Fin n → Bool) ℂ) = 1 := by
      apply Subtype.ext
      change ctqwMatrix (starSimpleGraph c ∅) γ t = 1
      rw [ctqwMatrix_eq_exp_prod, starSimpleGraph_adjMatrix_eq (Finset.notMem_empty c),
        starAdjMatrix_empty, smul_zero, NormedSpace.exp_zero]
    rw [h1]
    exact implementsWithAncilla_nil

/-- **Step 3 Star-Forest CTQW Circuit (`arXiv:2408.10553`, Section 3):**
Given any star forest `SF` on `{0, 1}ⁿ` (`n ≥ 1`), there exists an elementary `(n + 1)`-qubit
circuit cleanly implementing `e^{-i γ t A(SF)}` using a single ancilla qubit and at most
`4500 * 2^n * n` elementary gates. -/
theorem ctqw_on_star_forest {n : ℕ} (hn : 1 ≤ n) (SF : StarForestData (Fin n → Bool))
    (γ t : ℝ) :
    ∃ C : Circuit (n + 1), IsElementaryCircuit C ∧ C.length ≤ 4500 * 2 ^ n * n ∧
      ImplementsWithAncilla C
        ⟨@ctqwMatrix (Fin n → Bool) _ _ SF.graph SF.decAdj γ t,
          @ctqwMatrix_mem_unitaryGroup (Fin n → Bool) _ _ SF.graph SF.decAdj γ t⟩ := by
  -- Build each star's circuit and concatenate in reverse order so `Circuit.eval` multiplies
  -- them in list order!
  have hstar : ∀ u : Fin n → Bool,
      ∃ Cu : Circuit (n + 1), IsElementaryCircuit Cu ∧ Cu.length ≤ 4500 * (SF.leaves u).card * n ∧
        ImplementsWithAncilla Cu
          ⟨ctqwMatrix (starSimpleGraph u (SF.leaves u)) γ t,
            ctqwMatrix_mem_unitaryGroup _ _ _⟩ :=
    fun u ↦ ctqw_on_star hn u (SF.leaves u) (SF.not_mem_leaves u) γ t
  let Cu : (Fin n → Bool) → Circuit (n + 1) := fun u ↦ (hstar u).choose
  let Uu : (Fin n → Bool) → Matrix.unitaryGroup (Fin n → Bool) ℂ := fun u ↦
    ⟨ctqwMatrix (starSimpleGraph u (SF.leaves u)) γ t, ctqwMatrix_mem_unitaryGroup _ _ _⟩
  have hbuild : ∀ L : List (Fin n → Bool),
      ∃ C : Circuit (n + 1), IsElementaryCircuit C ∧
        C.length ≤ (L.map fun u ↦ 4500 * (SF.leaves u).card * n).sum ∧
        ImplementsWithAncilla C (L.map Uu).prod := by
    intro L
    induction L with
    | nil =>
      exact ⟨[], isElementaryCircuit_nil, by simp, implementsWithAncilla_nil⟩
    | cons u L ih =>
      obtain ⟨CL, hCL_elem, hCL_len, hCL_impl⟩ := ih
      have hu := (hstar u).choose_spec
      refine ⟨CL ++ Cu u, isElementaryCircuit_append hCL_elem hu.1, ?_, ?_⟩
      · simp only [List.length_append, List.map_cons, List.sum_cons]
        have hlen_u : (Cu u).length ≤ 4500 * (SF.leaves u).card * n := hu.2.1
        omega
      · simp only [List.map_cons, List.prod_cons]
        exact hCL_impl.append hu.2.2
  obtain ⟨C, hC_elem, hC_len, hC_impl⟩ := hbuild (Finset.univ : Finset (Fin n → Bool)).toList
  have hprod_eq :
      ((Finset.univ : Finset (Fin n → Bool)).toList.map Uu).prod =
        ⟨@ctqwMatrix (Fin n → Bool) _ _ SF.graph SF.decAdj γ t,
          @ctqwMatrix_mem_unitaryGroup (Fin n → Bool) _ _ SF.graph SF.decAdj γ t⟩ := by
    apply Subtype.ext
    change ((Finset.univ : Finset (Fin n → Bool)).toList.map Uu).prod.1 =
      @ctqwMatrix (Fin n → Bool) _ _ SF.graph SF.decAdj γ t
    rw [ctqw_starForest_eq_prod SF γ t]
    clear hC_impl hC_len hC_elem C
    induction (Finset.univ : Finset (Fin n → Bool)).toList with
    | nil => simp
    | cons u L ih =>
      simp only [List.map_cons, List.prod_cons, Submonoid.coe_mul, ih]
      rfl
  rw [hprod_eq] at hC_impl
  refine ⟨C, hC_elem, ?_, hC_impl⟩
  have hsum_le : (((Finset.univ : Finset (Fin n → Bool)).toList.map
      fun u ↦ 4500 * (SF.leaves u).card * n).sum) ≤ 4500 * 2 ^ n * n := by
    have hsum_eq : (((Finset.univ : Finset (Fin n → Bool)).toList.map
        fun u ↦ 4500 * (SF.leaves u).card * n).sum) =
        ∑ u : Fin n → Bool, 4500 * (SF.leaves u).card * n := by
      change (Multiset.map (fun u ↦ 4500 * (SF.leaves u).card * n)
        ((Finset.univ : Finset (Fin n → Bool)).toList : Multiset _)).sum = _
      rw [Finset.coe_toList]
      rfl
    rw [hsum_eq]
    have hfac : (∑ u : Fin n → Bool, 4500 * (SF.leaves u).card * n) =
        4500 * (∑ u : Fin n → Bool, (SF.leaves u).card) * n := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hfac]
    have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
    have hle := SF.sum_card_leaves_le
    rw [hcard] at hle
    exact Nat.mul_le_mul_right n (Nat.mul_le_mul_left 4500 hle)
  exact hC_len.trans hsum_le

end StarCTQWCircuit

/-! ### Formalization Note Witness: Unguarded Figure 3 Diagram on Isolated Vertices -/

section Fig3Witness

/-- **Witness for `README.md` `## Formalization Notes` (Figure 3, `main.tex:231-246`):**
In the unguarded Figure 3 circuit (where the central `R_x(α)` gate on the least significant working
qubit is controlled only on the remaining `n - 1` working qubits being `0`, without controlling on
the ancilla qubit being `|0⟩_a`), taking `n = 2`, `c = |00⟩`, `V' = {|10⟩}`, `C₁ = I`,
`C₂ = X ⊗ I`, and `α = π` (i.e. `γ t = π / 2`), the unguarded circuit maps the isolated vertex
`|11⟩ |0⟩_a` to `-i |01⟩ |1⟩_a ≠ |11⟩ |0⟩_a` (failing both to fix the isolated vertex and to
preserve the ancilla in `|0⟩_a`). Adding the ancilla-`|0⟩` control (equivalently canceling the
two SWAPs into `ctrlo^{\otimes n} R_x(α)` on the ancilla, as in `ctqw_on_star`) resolves this
exactly. -/
theorem fig3_unguarded_diagram_fails_on_isolated_vertex :
    let a : Fin 3 := 2
    let lsb : Fin 3 := 1
    let msb : Fin 3 := 0
    -- SWAP(lsb, a) via 3 CNOTs:
    let swapLA : Circuit 3 :=
      [placeCnot lsb a (by decide), placeCnot a lsb (by decide), placeCnot lsb a (by decide)]
    -- Controlled `C₂ = X_msb` (on `a = 1`):
    let ctrlC₂ : Circuit 3 := [placeCnot a msb (by decide)]
    -- `C²(X)` controlled on `msb = 0 ∧ lsb = 0`, target `a`:
    let ctrl00X : Circuit 3 :=
      [placeNot msb,
        placeNot lsb] ++ toffoliCircuit msb lsb a (by decide) (by decide) (by decide) ++
        [placeNot msb, placeNot lsb]
    -- Unguarded middle gate of Fig. 3: `ctrlo` on `msb`, `R_x(π)` on `lsb`, NO control on `a`:
    let fig3Mid : Circuit 3 :=
      [placeNot msb, placeCtrl (rxGate Real.pi) msb lsb (by decide), placeNot msb]
    let fig3Half : Circuit 3 := swapLA ++ ctrlC₂ ++ ctrl00X ++ [placeNot a]
    let fig3Circuit : Circuit 3 := circuitDagger fig3Half ++ fig3Mid ++ fig3Half
    let isolated : Fin 3 → Bool := ![true, true, false]
    let wrongOut : Fin 3 → Bool := ![false, true, true]
    fig3Circuit.eval (ket isolated) = (-Complex.I) • ket wrongOut ∧
      fig3Circuit.eval (ket isolated) ≠ ket isolated := by
  intro a lsb msb swapLA ctrlC₂ ctrl00X fig3Mid fig3Half fig3Circuit isolated wrongOut
  have hswap_eval : ∀ x : Fin 3 → Bool,
      swapLA.eval (ket x) = ket ![x 0, x 2, x 1] := by
    intro x
    simp only [swapLA, Circuit.eval_cons, Circuit.eval_nil, placeCnot_eval_ket]
    congr 1; ext i
    fin_cases i <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
      simp [a, lsb, hx1, hx2, Function.update]
  have hctrl00X_eval : ∀ x : Fin 3 → Bool,
      ctrl00X.eval (ket x) =
        ket (if x 0 = false ∧ x 1 = false then ![x 0, x 1, !x 2] else x) := by
    intro x
    simp only [ctrl00X, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
      placeNot_eval_ket, toffoliCircuit_eval_ket]
    congr 1; ext i
    fin_cases i <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
      simp [a, lsb, msb, hx0, hx1, hx2, Function.update]
  have hhalf_on_011 : fig3Half.eval (ket ![false, true, true]) = ket isolated := by
    simp only [fig3Half, ctrlC₂, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
      hswap_eval, placeCnot_eval_ket, hctrl00X_eval, placeNot_eval_ket]
    congr 1; ext i
    fin_cases i <;> simp [a, msb, isolated, Function.update]
  have hhalf_on_001 : fig3Half.eval (ket ![false, false, true]) = ket wrongOut := by
    simp only [fig3Half, ctrlC₂, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
      hswap_eval, placeCnot_eval_ket, hctrl00X_eval, placeNot_eval_ket]
    congr 1; ext i
    fin_cases i <;> simp [a, wrongOut, Function.update]
  have hmid_on_011 : fig3Mid.eval (ket ![false, true, true]) =
      (-Complex.I) • ket ![false, false, true] := by
    simp only [fig3Mid, Circuit.eval_cons, Circuit.eval_nil, placeNot_eval_ket]
    have hupd0 : Function.update (![false, true, true] : Fin 3 → Bool) msb (!false) =
        ![true, true, true] := by ext i; fin_cases i <;> simp [msb]
    rw [show (![false, true, true] : Fin 3 → Bool) msb = false by rfl, hupd0,
      placeCtrl_eval_ket, ite_pos_eq (by rfl), placeOne_eval_ket, Fintype.sum_bool]
    have hcos : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
    have hsin : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
    have hf : (rxGate Real.pi).1
        (fun _ ↦ false) (fun _ ↦ (![true, true, true] : Fin 3 → Bool) lsb) = -Complex.I := by
      simp [lsb, rxGate, su2Gate_apply, hcos, hsin]
    have ht : (rxGate Real.pi).1
        (fun _ ↦ true) (fun _ ↦ (![true, true, true] : Fin 3 → Bool) lsb) = 0 := by
      simp [lsb, rxGate, su2Gate_apply, hcos, hsin]
    rw [hf, ht, zero_smul, zero_add, map_smul, placeNot_eval_ket]
    congr 2; ext i; fin_cases i <;> simp [msb, lsb]
  have heval : fig3Circuit.eval (ket isolated) = (-Complex.I) • ket wrongOut := by
    simp only [fig3Circuit, Circuit.eval_append]
    rw [← hhalf_on_011, circuitDagger_eval_eval, hmid_on_011, map_smul, hhalf_on_001]
  refine ⟨heval, fun hcontra ↦ ?_⟩
  have h0 := congrArg (fun φ : Qubits 3 ↦ φ.ofLp isolated) (heval.symm.trans hcontra)
  have hne : isolated ≠ wrongOut := by
    intro h; have := congrFun h 0; simp [isolated, wrongOut] at this
  simp [ket_apply, hne] at h0

end Fig3Witness

end Papers.arxiv_2408_10553
