module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graham Farr, Kerri Morgan, "Graph
   polynomials: some questions on the edge", arXiv:2406.15746, https://arxiv.org/abs/2406.15746v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MultigraphChromatic
public import PaperLib.Combinatorics.SimpleGraph.TutteWhitney
public import Papers.arxiv_2406_15746.LambdaTutteWhitney
public import TauCeti.Combinatorics.Graph.Isomorphism

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Symmetric Ashkin–Teller Model, Gray Graphs, and $\lambda$-Tutte–Whitney Reductions

This module formalizes Section 3.2 (chromatic/Potts monochromatic-edge formulas, the symmetric
Ashkin–Teller partition function and its Ising and $4$-state Potts specializations), Figure 1
(`\label{fig:gray-graphs}`, M.C. Gray's two Tutte equivalent graphs with non-isomorphic cycle
matroids and distinct symmetric Ashkin–Teller partition functions), and Section 5.2
(`\label{thm:ashkin-teller-lambda-tutte-whitney}`, expressing the symmetric Ashkin–Teller
partition function via the $\lambda$-Tutte–Whitney function and binary-function
$\lambda$-reductions) of Graham Farr and Kerri Morgan, *"Graph polynomials: some questions on the
edge"* (`arXiv:2406.15746v1`), under standard Lean axioms.

## Formalization Notes

* **Prefactor sign in $Z_{\mathrm{SymAT}}(G; K, K)$ (Section 3.2, line 700)**: With
  $Z_{\mathrm{Potts}}(G; K, q) = \sum_f e^{-K|E^-(f)|}$ (line 494) and $Z_{\mathrm{SymAT}}$
  (lines 679–685), $Z_{\mathrm{SymAT}}(G; K, K) = e^{+3K|E|} Z_{\mathrm{Potts}}(G; 4K, 4)$
  (`symAshkinTellerPartition_self`), rather than $e^{-3K|E|} Z_{\mathrm{Potts}}(G; 4K, 4)$
  (`symAshkinTellerPartition_self_printed_sign_ne`).
* **Complex regime and self-dual locus in `\label{thm:ashkin-teller-lambda-tutte-whitney}`
  (Section 5.2, lines 1429–1435)**: As noted on line 750, Farr (2007b) uses $\lambda \in \mathbb{C}$
  when `ashkinTellerQuadC K K' < 2 * Real.sqrt 2`; on the self-dual curve
  `ashkinTellerQuadC K K' = 2 * Real.sqrt 2` ($K' \neq 0$), $\lambda = \sqrt{2} - 1 = \lambda^*$
  makes $(Q^{(\lambda)}f)(X) = |X|/2$ independent of $f$ (`realLambdaRank_selfDual_eq`).
-/

public section

namespace Papers.arxiv_2406_15746

open Set Function symmDiff
open scoped _root_.Graph _root_.Matroid

/-! ### 1. Symmetric Ashkin–Teller Partition Function and Ising / Potts Specializations -/

section SymmetricAshkinTeller
variable {α β : Type*} {G : _root_.Graph α β}
/-- Chromatic-polynomial evaluation identity (Section 3.2, line 480):
`P(G; q) = ∑ f : V(G) → Fin q, 0 ^ |E^+(f)| * 1 ^ |E^-(f)|` (with `0 ^ 0 = 1`). -/
theorem chromaticPoly_eval_eq_finsum_zero_pow_badEdges [Finite V(G)] [Finite E(G)] (q : ℕ) :
    (Polynomial.eval (q : ℤ) G.chromaticPoly : ℤ) =
      ∑ᶠ f : V(G) → Fin q, (0 : ℤ) ^ (G.badEdges f).ncard * (1 : ℤ) ^ (G.goodEdges f).ncard := by
  classical
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  have hE : E(G).Finite := Set.toFinite E(G)
  rw [_root_.Graph.eval_natCast_chromaticPoly, finsum_eq_sum_of_fintype]
  have hcol : G.Coloring (Fin q) ≃ {f : V(G) → Fin q // G.badEdges f = ∅} :=
    { toFun := fun c ↦ ⟨c, eq_empty_of_forall_notMem fun e he ↦ by
        obtain ⟨x, y, hlink⟩ := G.exists_isLink_of_mem_edgeSet (G.badEdges_subset_edgeSet _ he)
        exact c.ne_of_isLink hlink hlink.left_mem hlink.right_mem (hlink.mem_badEdges_iff.mp he)⟩
      invFun := fun ⟨f, hf⟩ ↦ ⟨f, fun e x y hlink hx hy heq ↦
        (hf ▸ notMem_empty e) (hlink.mem_badEdges_iff.mpr (by simpa using heq))⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  rw [Nat.card_congr hcol, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  push_cast; refine Finset.sum_congr rfl fun f _ ↦ ?_
  by_cases h : G.badEdges f = ∅
  · simp [h]
  · have hne : (G.badEdges f).ncard ≠ 0 := fun h0 ↦
      h ((Set.ncard_eq_zero (hs := hE.subset (G.badEdges_subset_edgeSet f))).mp h0)
    simp [h, zero_pow hne]
/-- Monochromatic-edge reformulation of the Potts partition function (Section 3.2, footnote 1):
`∑ f : V(G) → Fin q, exp (K * |E^+(f)|) = exp (K * |E(G)|) * Z_Potts(G; K, q)`. -/
theorem finsum_exp_badEdges_eq_exp_mul_pottsPartition [Finite V(G)] [Finite E(G)]
    (K : ℝ) (q : ℕ) :
    (∑ᶠ f : V(G) → Fin q, Real.exp (K * ((G.badEdges f).ncard : ℝ))) =
      Real.exp (K * (E(G).ncard : ℝ)) * G.pottsPartition K q := by
  classical
  cases nonempty_fintype V(G)
  rw [_root_.Graph.pottsPartition_def, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hcnt : ((G.badEdges f).ncard : ℝ) + ((G.goodEdges f).ncard : ℝ) = E(G).ncard := by
    exact_mod_cast G.ncard_badEdges_add_ncard_goodEdges f
  rw [← Real.exp_add]; congr 1; linear_combination K * hcnt
/-- The partition function $Z_{\mathrm{SymAT}}(G; K, K')$ of the symmetric Ashkin–Teller model. -/
noncomputable def symAshkinTellerPartition (G : _root_.Graph α β) (K K' : ℝ) : ℝ :=
  Real.exp ((2 * K + K') * (E(G).ncard : ℝ)) * ∑ᶠ σ : V(G) → ℤˣ, ∑ᶠ τ : V(G) → ℤˣ,
    Real.exp (-2 * K * ((G.goodEdges σ).ncard : ℝ) - 2 * K * ((G.goodEdges τ).ncard : ℝ) -
      2 * K' * ((G.goodEdges (σ * τ)).ncard : ℝ))
/-- Unfolded definition of `symAshkinTellerPartition`. -/
theorem symAshkinTellerPartition_def (G : _root_.Graph α β) (K K' : ℝ) :
    symAshkinTellerPartition G K K' = Real.exp ((2 * K + K') * (E(G).ncard : ℝ)) *
      ∑ᶠ σ : V(G) → ℤˣ, ∑ᶠ τ : V(G) → ℤˣ,
        Real.exp (-2 * K * ((G.goodEdges σ).ncard : ℝ) - 2 * K * ((G.goodEdges τ).ncard : ℝ) -
          2 * K' * ((G.goodEdges (σ * τ)).ncard : ℝ)) := by rfl
/-- Monochromatic (`badEdges`, $E^+$) reformulation of `symAshkinTellerPartition`. -/
theorem symAshkinTellerPartition_eq_finsum_badEdges [Finite V(G)] [Finite E(G)] (K K' : ℝ) :
    symAshkinTellerPartition G K K' = Real.exp (-(2 * K + K') * (E(G).ncard : ℝ)) *
      ∑ᶠ σ : V(G) → ℤˣ, ∑ᶠ τ : V(G) → ℤˣ,
        Real.exp (2 * K * ((G.badEdges σ).ncard : ℝ) + 2 * K * ((G.badEdges τ).ncard : ℝ) +
          2 * K' * ((G.badEdges (σ * τ)).ncard : ℝ)) := by
  classical
  cases nonempty_fintype V(G)
  rw [symAshkinTellerPartition_def, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have h (ν : V(G) → ℤˣ) : ((G.badEdges ν).ncard : ℝ) + ((G.goodEdges ν).ncard : ℝ) =
      E(G).ncard := by exact_mod_cast G.ncard_badEdges_add_ncard_goodEdges ν
  rw [← Real.exp_add, ← Real.exp_add]; congr 1
  linear_combination -2 * K * h σ - 2 * K * h τ - 2 * K' * h (σ * τ)
/-- At $K' = 0$, $Z_{\mathrm{SymAT}}(G; K, 0) = Z_{\mathrm{Ising}}(G; K)^2$. -/
theorem symAshkinTellerPartition_zero_right [Finite V(G)] [Finite E(G)] (K : ℝ) :
    symAshkinTellerPartition G K 0 = (G.isingPartition K) ^ 2 := by
  classical
  cases nonempty_fintype V(G)
  rw [symAshkinTellerPartition_def, G.isingPartition_eq_exp_mul_finsum_good K]
  simp only [finsum_eq_sum_of_fintype, mul_zero, add_zero]
  rw [mul_pow, show Real.exp (2 * K * (E(G).ncard : ℝ)) = Real.exp (K * (E(G).ncard : ℝ)) ^ 2 by
    rw [sq, ← Real.exp_add]; congr 1; ring]
  congr 1; rw [sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [← Real.exp_add]; congr 1; ring
private def spinPairEquivFinFour : ℤˣ × ℤˣ ≃ Fin 4 where
  toFun p := match p.1 == 1, p.2 == 1 with
    | true, true => 0 | true, false => 1 | false, true => 2 | false, false => 3
  invFun | 0 => (1, 1) | 1 => (1, -1) | 2 => (-1, 1) | 3 => (-1, -1)
  left_inv p := by
    rcases Int.units_eq_one_or p.1 with h1 | h1 <;>
      rcases Int.units_eq_one_or p.2 with h2 | h2 <;> cases p <;> simp_all only [Fin.isValue] <;>
      decide
  right_inv i := by fin_cases i <;> decide
private theorem goodEdges_ncard_sum_eq_two_mul [Finite E(G)] (σ τ : V(G) → ℤˣ) :
    (G.goodEdges σ).ncard + (G.goodEdges τ).ncard + (G.goodEdges (σ * τ)).ncard =
      2 * (G.goodEdges fun v ↦ spinPairEquivFinFour (σ v, τ v)).ncard := by
  classical
  have hE : E(G).Finite := Set.toFinite E(G)
  have hcard {C : Type} (f : V(G) → C) :
      (G.goodEdges f).ncard = ∑ e ∈ hE.toFinset, if e ∈ G.goodEdges f then 1 else 0 := by
    rw [ncard_eq_toFinset_card _ (hE.subset (G.goodEdges_subset_edgeSet f)),
      show (hE.subset (G.goodEdges_subset_edgeSet f)).toFinset =
        hE.toFinset.filter (· ∈ G.goodEdges f) by ext e; simp, Finset.card_filter]
  rw [hcard σ, hcard τ, hcard (σ * τ), hcard (fun v ↦ spinPairEquivFinFour (σ v, τ v)),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  obtain ⟨x, y, hlink⟩ := G.exists_isLink_of_mem_edgeSet (hE.mem_toFinset.mp he)
  simp only [hlink.mem_goodEdges_iff, Pi.mul_apply, spinPairEquivFinFour.injective.ne_iff]
  rcases Int.units_eq_one_or (σ ⟨x, hlink.left_mem⟩) with h1 | h1 <;>
    rcases Int.units_eq_one_or (σ ⟨y, hlink.right_mem⟩) with h2 | h2 <;>
    rcases Int.units_eq_one_or (τ ⟨x, hlink.left_mem⟩) with h3 | h3 <;>
    rcases Int.units_eq_one_or (τ ⟨y, hlink.right_mem⟩) with h4 | h4 <;> simp [h1, h2, h3, h4]
/-- At $K' = K$, $Z_{\mathrm{SymAT}}(G; K, K) = e^{3K|E(G)|} Z_{\mathrm{Potts}}(G; 4K, 4)$. -/
theorem symAshkinTellerPartition_self [Finite V(G)] [Finite E(G)] (K : ℝ) :
    symAshkinTellerPartition G K K =
      Real.exp (3 * K * (E(G).ncard : ℝ)) * G.pottsPartition (4 * K) 4 := by
  classical
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  rw [symAshkinTellerPartition_def, _root_.Graph.pottsPartition_def,
    show (2 * K + K) * (E(G).ncard : ℝ) = 3 * K * (E(G).ncard : ℝ) by ring]
  congr 1; simp only [finsum_eq_sum_of_fintype]; rw [← Fintype.sum_prod_type']
  let eqv : ((V(G) → ℤˣ) × (V(G) → ℤˣ)) ≃ (V(G) → Fin 4) :=
    { toFun := fun p v ↦ spinPairEquivFinFour (p.1 v, p.2 v)
      invFun := fun f ↦ (fun v ↦ (spinPairEquivFinFour.symm (f v)).1,
        fun v ↦ (spinPairEquivFinFour.symm (f v)).2)
      left_inv := fun p ↦ by ext v <;> simp
      right_inv := fun f ↦ funext fun v ↦ by simp }
  refine Fintype.sum_equiv eqv _ _ fun p ↦ ?_
  have hcnt : ((G.goodEdges p.1).ncard : ℝ) + ((G.goodEdges p.2).ncard : ℝ) +
      ((G.goodEdges (p.1 * p.2)).ncard : ℝ) = 2 * ((G.goodEdges (eqv p)).ncard : ℝ) := by
    exact_mod_cast goodEdges_ncard_sum_eq_two_mul p.1 p.2
  congr 1; linear_combination -2 * K * hcnt
/-- Inverse Potts form:
$Z_{\mathrm{Potts}}(G; 4K, 4) = e^{-3K|E(G)|} Z_{\mathrm{SymAT}}(G; K, K)$. -/
theorem pottsPartition_four_eq_exp_mul_symAshkinTellerPartition [Finite V(G)] [Finite E(G)]
    (K : ℝ) : G.pottsPartition (4 * K) 4 =
      Real.exp (-3 * K * (E(G).ncard : ℝ)) * symAshkinTellerPartition G K K := by
  rw [symAshkinTellerPartition_self, ← mul_assoc, ← Real.exp_add,
    show -3 * K * (E(G).ncard : ℝ) + 3 * K * (E(G).ncard : ℝ) = 0 by ring, Real.exp_zero, one_mul]
/-- Counterexample on the two-edge digon at $K = \log 2$ refuting the printed $-3K|E|$ sign. -/
theorem symAshkinTellerPartition_self_printed_sign_ne :
    let G : _root_.Graph Bool Bool := _root_.Graph.banana false true (Set.univ : Set Bool)
    symAshkinTellerPartition G (Real.log 2) (Real.log 2) ≠
      Real.exp (-3 * Real.log 2 * (E(G).ncard : ℝ)) * G.pottsPartition (4 * Real.log 2) 4 := by
  intro G
  have hE : E(G).ncard = 2 := by
    rw [_root_.Graph.edgeSet_banana,
      show (Set.univ : Set Bool) = {false, true} by ext b; cases b <;> simp,
      ncard_pair Bool.false_ne_true]
  rw [symAshkinTellerPartition_self, hE, _root_.Graph.banana_univ_pottsPartition]; intro hEq
  have hp : 0 < (4 : ℝ) + (4 : ℝ) * ((4 : ℝ) - 1) * Real.exp (-2 * (4 * Real.log 2)) := by
    positivity
  have hlt : Real.exp (-3 * Real.log 2 * (2 : ℕ)) < Real.exp (3 * Real.log 2 * (2 : ℕ)) := by
    apply Real.exp_lt_exp.mpr; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); push_cast; linarith
  exact hlt.ne (mul_right_cancel₀ hp.ne' hEq).symm

end SymmetricAshkinTeller

/-! ### 2. The Two Gray Graphs, Tutte Equivalence, and Symmetric Ashkin–Teller Separation -/

section GrayGraphs
private def multigraphOfEndpoints {α β : Type*} (ends : β → α × α) : _root_.Graph α β where
  vertexSet := Set.univ; edgeSet := Set.univ
  IsLink e x y := (x = (ends e).1 ∧ y = (ends e).2) ∨ (x = (ends e).2 ∧ y = (ends e).1)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨(ends e).1, (ends e).2, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _
private def grayEndpoints₁ : Fin 10 → Fin 6 × Fin 6 :=
  ![(0, 1), (0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (1, 4), (3, 4), (2, 5), (4, 5)]
private def grayEndpoints₂ : Fin 10 → Fin 6 × Fin 6 :=
  ![(0, 1), (2, 3), (0, 2), (1, 2), (3, 5), (2, 3), (1, 4), (3, 4), (2, 5), (4, 5)]
/-- The first (left) $6$-vertex, $10$-edge Gray multigraph from Figure 1. -/
def grayGraph₁ : _root_.Graph (Fin 6) (Fin 10) := multigraphOfEndpoints grayEndpoints₁
/-- The second (right) $6$-vertex, $10$-edge Gray multigraph from Figure 1. -/
def grayGraph₂ : _root_.Graph (Fin 6) (Fin 10) := multigraphOfEndpoints grayEndpoints₂
@[simp] theorem grayGraph₁_vertexSet : V(grayGraph₁) = Set.univ := by rfl
@[simp] theorem grayGraph₁_edgeSet : E(grayGraph₁) = Set.univ := by rfl
@[simp] theorem grayGraph₂_vertexSet : V(grayGraph₂) = Set.univ := by rfl
@[simp] theorem grayGraph₂_edgeSet : E(grayGraph₂) = Set.univ := by rfl
private theorem card_filter_univ_eq_countP {n : ℕ} (p : Fin n → Bool) :
    (Finset.univ.filter fun x ↦ p x = true).card = (List.finRange n).countP p := by
  rw [Finset.card_filter, ← List.toFinset_finRange, List.sum_toFinset _ (List.nodup_finRange n)]
  induction (List.finRange n) with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
    cases p a <;> simp [Nat.add_comm]
private def bitAt (x i : ℕ) : Bool := (x / 2 ^ i) % 2 == 1
private theorem bitAt_zero (x : ℕ) : bitAt x 0 = (x % 2 == 1) := by simp [bitAt]
private theorem bitAt_succ (x i : ℕ) : bitAt x (i + 1) = bitAt (x / 2) i := by
  simp [bitAt, pow_succ', ← Nat.div_div_eq_div_mul]
private theorem bitAt_inj : ∀ (m x y : ℕ), x < 2 ^ m → y < 2 ^ m →
    (∀ i < m, bitAt x i = bitAt y i) → x = y
  | 0, _, _, _, _, _ => by omega
  | m + 1, x, y, hx, hy, h => by
    have h0 := h 0 (by omega)
    rw [bitAt_zero, bitAt_zero, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq] at h0
    have hd := bitAt_inj m (x / 2) (y / 2) (by rw [pow_succ'] at hx; omega)
      (by rw [pow_succ'] at hy; omega) fun i hi ↦ by
      simpa only [bitAt_succ] using h (i + 1) (by omega)
    omega
private def popcount : ℕ → ℕ → ℕ | 0, _ => 0 | d + 1, x => (x % 2) + popcount d (x / 2)
private def isSubmask : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | d + 1, s, m => (!(s % 2 == 1) || (m % 2 == 1)) && isSubmask d (s / 2) (m / 2)
private theorem isSubmask_eq_true : ∀ (d s m : ℕ),
    isSubmask d s m = true ↔ ∀ i < d, bitAt s i = true → bitAt m i = true
  | 0, _, _ => by simp [isSubmask]
  | d + 1, s, m => by
    simp only [isSubmask, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq, beq_eq_false_iff_ne, isSubmask_eq_true d]
    refine ⟨fun ⟨h0, hd⟩ i hi hs ↦ ?_, fun h ↦ ⟨?_, fun i hi hs ↦ ?_⟩⟩
    · cases i with
      | zero => rw [bitAt_zero, beq_iff_eq] at hs ⊢; omega
      | succ j => rw [bitAt_succ] at hs ⊢; exact hd j (by omega) hs
    · have h0 := h 0 (by omega); rw [bitAt_zero, bitAt_zero, beq_iff_eq, beq_iff_eq] at h0; omega
    · have hi' := h (i + 1) (by omega) (by rwa [bitAt_succ]); rwa [bitAt_succ] at hi'
private def xorN : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | d + 1, x, y => (if (x % 2 == 1) == (y % 2 == 1) then 0 else 1) + 2 * xorN d (x / 2) (y / 2)
private theorem xorN_lt : ∀ (d x y : ℕ), xorN d x y < 2 ^ d
  | 0, _, _ => by simp [xorN]
  | d + 1, x, y => by
    have := xorN_lt d (x / 2) (y / 2); simp only [xorN, pow_succ']; split_ifs <;> omega
private theorem bitAt_xorN : ∀ (d x y i : ℕ), i < d →
    bitAt (xorN d x y) i = (!(bitAt x i == bitAt y i))
  | 0, _, _, _, hi => by omega
  | d + 1, x, y, 0, _ => by
    have hmod : xorN (d + 1) x y % 2 = if (x % 2 == 1) == (y % 2 == 1) then 0 else 1 := by
      simp only [xorN]; split_ifs <;> omega
    rw [bitAt_zero, bitAt_zero, bitAt_zero, hmod]; cases (x % 2 == 1) <;> cases (y % 2 == 1) <;> rfl
  | d + 1, x, y, i + 1, hi => by
    have hdiv : xorN (d + 1) x y / 2 = xorN d (x / 2) (y / 2) := by
      simp only [xorN]; split_ifs <;> omega
    rw [bitAt_succ, bitAt_succ x, bitAt_succ y, hdiv, bitAt_xorN d (x / 2) (y / 2) i (by omega)]
private def binSum : ℕ → (ℕ → ℕ) → ℕ
  | 0, f => f 0 | d + 1, f => binSum d (fun x ↦ f (2 * x)) + binSum d (fun x ↦ f (2 * x + 1))
private theorem sum_range_two_mul : ∀ (n : ℕ) (f : ℕ → ℕ), ∑ x ∈ Finset.range (2 * n), f x =
    (∑ x ∈ Finset.range n, f (2 * x)) + ∑ x ∈ Finset.range n, f (2 * x + 1)
  | 0, _ => rfl
  | n + 1, f => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ _ n, Finset.sum_range_succ _ n, sum_range_two_mul n]; omega
private theorem binSum_eq_sum_range : ∀ (d : ℕ) (f : ℕ → ℕ),
    binSum d f = ∑ x ∈ Finset.range (2 ^ d), f x
  | 0, f => by simp [binSum]
  | d + 1, f => by
    rw [binSum, binSum_eq_sum_range d, binSum_eq_sum_range d,
      show 2 ^ (d + 1) = 2 * 2 ^ d by ring, sum_range_two_mul]
private theorem binSum_eq_sum_fin (d n : ℕ) (h : 2 ^ d = n) (f : ℕ → ℕ) :
    binSum d f = ∑ x : Fin n, f x.1 := by
  subst h; rw [binSum_eq_sum_range, Fin.sum_univ_eq_sum_range]
private def binAll : ℕ → (ℕ → Bool) → Bool
  | 0, p => p 0 | d + 1, p => binAll d (fun x ↦ p (2 * x)) && binAll d (fun x ↦ p (2 * x + 1))
private theorem binAll_eq_true : ∀ (d : ℕ) (p : ℕ → Bool),
    binAll d p = true ↔ ∀ x < 2 ^ d, p x = true
  | 0, p => by simp [binAll]
  | d + 1, p => by
    simp only [binAll, Bool.and_eq_true, binAll_eq_true d, pow_succ']
    refine ⟨fun ⟨h0, h1⟩ x hx ↦ ?_, fun h ↦ ⟨fun x hx ↦ h (2 * x) (by omega),
      fun x hx ↦ h (2 * x + 1) (by omega)⟩⟩
    by_cases he : x % 2 = 0
    · convert h0 (x / 2) (by omega) using 1; congr 1; omega
    · convert h1 (x / 2) (by omega) using 1; congr 1; omega
private theorem countP_bitAt_ten {x : ℕ} (hx : x < 1024) :
    (List.finRange 10).countP (fun i : Fin 10 ↦ bitAt x i.1) = popcount 10 x :=
  beq_iff_eq.mp ((binAll_eq_true 10 fun u ↦
    ((List.finRange 10).countP fun i : Fin 10 ↦ bitAt u i.1) == popcount 10 u).mp (by decide) x hx)
private def forceNat (n : ℕ) : ℕ := match n with | 0 => 0 | m + 1 => m + 1
private theorem forceNat_eq (n : ℕ) : forceNat n = n := by cases n <;> rfl
private inductive NatTree : Type | leaf : ℕ → NatTree | node : NatTree → NatTree → NatTree
  deriving DecidableEq
private def forceTree : NatTree → NatTree
  | .leaf v => match v with | 0 => .leaf 0 | m + 1 => .leaf (m + 1)
  | .node l r =>
    match forceTree l, forceTree r with
    | l'@(.leaf _), r'@(.leaf _) => .node l' r' | l'@(.leaf _), r'@(.node _ _) => .node l' r'
    | l'@(.node _ _), r'@(.leaf _) => .node l' r' | l'@(.node _ _), r'@(.node _ _) => .node l' r'
private theorem forceTree_eq : ∀ t : NatTree, forceTree t = t
  | .leaf 0 => rfl | .leaf (_ + 1) => rfl
  | .node l r => by
    unfold forceTree; rw [forceTree_eq l, forceTree_eq r]; cases l <;> cases r <;> rfl
private def appStrictTree {α : Type} (t : NatTree) (k : NatTree → α) : α :=
  match forceTree t with | .leaf v => k (.leaf v) | .node l r => k (.node l r)
private theorem appStrictTree_eq {α : Type} (t : NatTree) (k : NatTree → α) :
    appStrictTree t k = k t := by unfold appStrictTree; rw [forceTree_eq]; cases t <;> rfl
private def ofFnTree : ℕ → (ℕ → ℕ) → NatTree
  | 0, f => .leaf (f 0)
  | d + 1, f => .node (ofFnTree d fun x ↦ f (2 * x)) (ofFnTree d fun x ↦ f (2 * x + 1))
private def mapTree (g : ℕ → ℕ) : NatTree → NatTree
  | .leaf v => .leaf (g v) | .node l r => .node (mapTree g l) (mapTree g r)
private theorem mapTree_ofFnTree (g : ℕ → ℕ) : ∀ (d : ℕ) (f : ℕ → ℕ),
    mapTree g (ofFnTree d f) = ofFnTree d (fun x ↦ g (f x))
  | 0, _ => rfl | d + 1, f => by simp [ofFnTree, mapTree, mapTree_ofFnTree g d]
private def getTree : NatTree → ℕ → ℕ
  | .leaf v, _ => v | .node l r, k => if k % 2 = 1 then getTree r (k / 2) else getTree l (k / 2)
private theorem getTree_ofFnTree : ∀ (d : ℕ) (f : ℕ → ℕ) (k : ℕ),
    k < 2 ^ d → getTree (ofFnTree d f) k = f k
  | 0, _, 0, _ => rfl | 0, _, _ + 1, hk => by omega
  | d + 1, _, k, hk => by
    rw [pow_succ'] at hk; simp only [ofFnTree, getTree]; split_ifs <;>
      · rw [getTree_ofFnTree d _ (k / 2) (by omega)]; congr 1; omega
private def zeroTree : ℕ → NatTree
  | 0 => .leaf 0 | d + 1 => appStrictTree (zeroTree d) fun t ↦ .node t t
private theorem zeroTree_eq_ofFnTree : ∀ d : ℕ, zeroTree d = ofFnTree d (fun _ ↦ 0)
  | 0 => rfl | d + 1 => by simp [zeroTree, appStrictTree_eq, ofFnTree, zeroTree_eq_ofFnTree d]
private def addTree : NatTree → NatTree → NatTree
  | .leaf a, .leaf b => .leaf (forceNat (a + b))
  | .node l₁ r₁, .node l₂ r₂ => .node (addTree l₁ l₂) (addTree r₁ r₂) | t, _ => t
private theorem addTree_ofFnTree : ∀ (d : ℕ) (f g : ℕ → ℕ),
    addTree (ofFnTree d f) (ofFnTree d g) = ofFnTree d (fun x ↦ f x + g x)
  | 0, _, _ => by simp [ofFnTree, addTree, forceNat_eq]
  | d + 1, _, _ => by simp [ofFnTree, addTree, addTree_ofFnTree d]
private def addAtTree : NatTree → ℕ → ℕ → NatTree
  | .leaf v, _, δ => .leaf (forceNat (v + δ))
  | .node l r, k, δ =>
    if k % 2 = 1 then .node l (addAtTree r (k / 2) δ) else .node (addAtTree l (k / 2) δ) r
private theorem addAtTree_ofFnTree : ∀ (d : ℕ) (f : ℕ → ℕ) (m δ : ℕ), m < 2 ^ d →
    addAtTree (ofFnTree d f) m δ = ofFnTree d (fun x ↦ f x + if x = m then δ else 0)
  | 0, _, 0, _, _ => by simp [ofFnTree, addAtTree, forceNat_eq] | 0, _, _ + 1, _, hm => by omega
  | d + 1, _, m, δ, hm => by
    rw [pow_succ'] at hm; simp only [ofFnTree, addAtTree]; split_ifs <;>
      · rw [addAtTree_ofFnTree d _ (m / 2) δ (by omega)]
        congr 1 <;> refine congrArg (ofFnTree d) (funext fun x ↦ ?_) <;>
          (congr 1; split_ifs <;> omega)
private def binFoldTree : ℕ → (ℕ → NatTree → NatTree) → NatTree → NatTree
  | 0, f, a => f 0 a
  | d + 1, f, a => if 2 ≤ d then
      appStrictTree (binFoldTree d (fun x ↦ f (2 * x)) a) fun a' ↦
        binFoldTree d (fun x ↦ f (2 * x + 1)) a'
    else binFoldTree d (fun x ↦ f (2 * x + 1)) (binFoldTree d (fun x ↦ f (2 * x)) a)
private theorem binFoldTree_addAtTree : ∀ (d e : ℕ) (idx : ℕ → ℕ),
    (∀ x < 2 ^ d, idx x < 2 ^ e) → ∀ (g : ℕ → ℕ),
      binFoldTree d (fun x t ↦ addAtTree t (idx x) 1) (ofFnTree e g) =
        ofFnTree e (fun m ↦ g m + binSum d fun x ↦ if m = idx x then 1 else 0)
  | 0, e, idx, hidx, g => by
    simp only [binFoldTree, binSum, addAtTree_ofFnTree e g (idx 0) 1 (hidx 0 (by omega))]
  | d + 1, e, _, hidx, _ => by
    rw [pow_succ'] at hidx; rw [binFoldTree]
    have h0 := binFoldTree_addAtTree d e _ (fun x hx ↦ hidx (2 * x) (by omega))
    have h1 := binFoldTree_addAtTree d e _ (fun x hx ↦ hidx (2 * x + 1) (by omega))
    split_ifs
    · rw [appStrictTree_eq, h0, h1]
      exact congrArg (ofFnTree e) (funext fun m ↦ by simp only [binSum, add_assoc])
    · rw [h0, h1]
      exact congrArg (ofFnTree e) (funext fun m ↦ by simp only [binSum, add_assoc])
private def supersetSum : NatTree → NatTree
  | .leaf v => .leaf v
  | .node l r =>
    appStrictTree (supersetSum l) fun l' ↦
      appStrictTree (supersetSum r) fun r' ↦ .node (forceTree (addTree l' r')) r'
private theorem supersetSum_ofFnTree : ∀ (d : ℕ) (f : ℕ → ℕ),
    supersetSum (ofFnTree d f) =
      ofFnTree d (fun s ↦ binSum d fun m ↦ if isSubmask d s m then f m else 0)
  | 0, _ => by simp [supersetSum, ofFnTree, binSum, isSubmask]
  | d + 1, f => by
    simp only [supersetSum, appStrictTree_eq, forceTree_eq, ofFnTree, supersetSum_ofFnTree d,
      addTree_ofFnTree]
    have hs00 (s m : ℕ) : isSubmask (d + 1) (2 * s) (2 * m) = isSubmask d s m := by
      simp [isSubmask, show (2 * s) % 2 = 0 by omega, show 2 * s / 2 = s by omega,
        show 2 * m / 2 = m by omega]
    have hs01 (s m : ℕ) : isSubmask (d + 1) (2 * s) (2 * m + 1) = isSubmask d s m := by
      simp [isSubmask, show (2 * s) % 2 = 0 by omega, show 2 * s / 2 = s by omega,
        show (2 * m + 1) / 2 = m by omega]
    have hs10 (s m : ℕ) : isSubmask (d + 1) (2 * s + 1) (2 * m) = false := by
      simp [isSubmask, show (2 * s + 1) % 2 = 1 by omega, show (2 * m) % 2 = 0 by omega]
    have hs11 (s m : ℕ) : isSubmask (d + 1) (2 * s + 1) (2 * m + 1) = isSubmask d s m := by
      simp [isSubmask, show (2 * s + 1) % 2 = 1 by omega, show (2 * m + 1) % 2 = 1 by omega,
        show (2 * s + 1) / 2 = s by omega, show (2 * m + 1) / 2 = m by omega]
    congr 1 <;> refine congrArg (ofFnTree d) (funext fun s ↦ ?_)
    · simp only [binSum, hs00, hs01]
    · have hz : (binSum d fun m ↦
          if isSubmask (d + 1) (2 * s + 1) (2 * m) then f (2 * m) else 0) = 0 := by
        rw [binSum_eq_sum_fin d _ rfl]; exact Finset.sum_eq_zero fun m _ ↦ by simp [hs10 s m.1]
      simp only [binSum, hz, zero_add, hs11]
private def xorTripleSum : NatTree → NatTree → NatTree → ℕ
  | .leaf a, .leaf b, .leaf c => a * b * c
  | .node al ar, .node bl br, .node cl cr =>
    xorTripleSum al bl cl + xorTripleSum ar br cl + xorTripleSum al br cr + xorTripleSum ar bl cr
  | _, _, _ => 0
private theorem xorTripleSum_ofFnTree : ∀ (d : ℕ) (f g h : ℕ → ℕ),
    xorTripleSum (ofFnTree d f) (ofFnTree d g) (ofFnTree d h) =
      binSum d fun s ↦ binSum d fun t ↦ f s * g t * h (xorN d s t)
  | 0, _, _, _ => by simp [xorTripleSum, ofFnTree, binSum, xorN]
  | d + 1, _, _, _ => by
    simp only [xorTripleSum, ofFnTree, xorTripleSum_ofFnTree d, binSum]
    have hd0 (x : ℕ) : 2 * x / 2 = x := by omega
    have hd1 (x : ℕ) : (2 * x + 1) / 2 = x := by omega
    have h00 (s t : ℕ) : xorN (d + 1) (2 * s) (2 * t) = 2 * xorN d s t := by simp [xorN, hd0]
    have h11 (s t : ℕ) : xorN (d + 1) (2 * s + 1) (2 * t + 1) = 2 * xorN d s t := by
      simp [xorN, hd1]
    have h01 (s t : ℕ) : xorN (d + 1) (2 * s) (2 * t + 1) = 2 * xorN d s t + 1 := by
      simp [xorN, hd0, hd1]; omega
    have h10 (s t : ℕ) : xorN (d + 1) (2 * s + 1) (2 * t) = 2 * xorN d s t + 1 := by
      simp [xorN, hd0, hd1]; omega
    simp_rw [h00, h11, h01, h10, binSum_eq_sum_fin d (2 ^ d) rfl, Finset.sum_add_distrib]; omega
private theorem ite_one_zero_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then 1 else 0) = (if Q then 1 else 0) := by
  by_cases hP : P
  · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hP).elim, ite_eq_left_iff.mpr fun hn ↦ (hn (h.mp hP)).elim]
  · rw [ite_eq_right_iff.mpr fun hp ↦ (hP hp).elim,
      ite_eq_right_iff.mpr fun hq ↦ (hP (h.mpr hq)).elim]
private noncomputable def bitmaskEquivBoolFun (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → Bool) :=
  Equiv.ofBijective (fun x i ↦ bitAt x.1 i.1) <| (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun x y h ↦ Fin.ext <| bitAt_inj m x.1 y.1 x.2 y.2 fun i hi ↦ congrFun h ⟨i, hi⟩, by simp⟩
private def bitmaskSet (s : Fin 1024) : Set (Fin 10) := {e | bitAt s.1 e.1 = true}
private noncomputable def bitmaskEquivSet : Fin 1024 ≃ Set (Fin 10) :=
  (bitmaskEquivBoolFun 10).trans
    { toFun := fun f ↦ {e | f e = true}
      invFun := fun S e ↦ @decide (e ∈ S) (Classical.propDecidable _)
      left_inv := fun f ↦ funext fun e ↦ by simp
      right_inv := fun S ↦ ext fun e ↦ by simp }
private def badEdgeMask (ends : Fin 10 → Fin 6 × Fin 6) (c : ℕ) : ℕ :=
  (List.finRange 10).foldl (fun acc (e : Fin 10) ↦
    if bitAt c (ends e).1.1 == bitAt c (ends e).2.1 then acc ||| 2 ^ e.1 else acc) 0
private def compPowTree (ends : Fin 10 → Fin 6 × Fin 6) : NatTree :=
  supersetSum (binFoldTree 6 (fun c t ↦ addAtTree t (badEdgeMask ends c) 1) (zeroTree 10))
private theorem badEdgeMask_spec_of_binAll (ends : Fin 10 → Fin 6 × Fin 6)
    (h : binAll 6 (fun c ↦ (decide (badEdgeMask ends c < 1024)) &&
      (List.finRange 10).all fun i ↦
        bitAt (badEdgeMask ends c) i.1 == (bitAt c (ends i).1.1 == bitAt c (ends i).2.1)) =
      true) :
    ∀ c < 64, badEdgeMask ends c < 1024 ∧ ∀ (i : Fin 10),
      bitAt (badEdgeMask ends c) i.1 = (bitAt c (ends i).1.1 == bitAt c (ends i).2.1) := by
  intro c hc; have hall := (binAll_eq_true 6 _).mp h c hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hall
  exact ⟨hall.1, fun i ↦ hall.2 i (List.mem_finRange i)⟩
private theorem cycleMatroid_rk_bitmaskSet (ends : Fin 10 → Fin 6 × Fin 6)
    (hmask : ∀ c < 64, badEdgeMask ends c < 1024 ∧ ∀ (i : Fin 10),
      bitAt (badEdgeMask ends c) i.1 = (bitAt c (ends i).1.1 == bitAt c (ends i).2.1))
    (s : Fin 1024) :
    (multigraphOfEndpoints ends).cycleMatroid.rk (bitmaskSet s) =
      6 - Nat.log2 (getTree (compPowTree ends) s.1) := by
  classical
  let G := multigraphOfEndpoints ends; let H := G.restrict (bitmaskSet s)
  have hHV : V(H) = Set.univ := by simp [H, G, multigraphOfEndpoints]
  have _ : Finite V(H) := by rw [hHV]; infer_instance
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
  let monoSet : Finset (Fin 6 → Bool) :=
    Finset.univ.filter fun f ↦ ∀ e : Fin 10, bitAt s.1 e.1 = true → f (ends e).1 = f (ends e).2
  have hpow : 2 ^ H.componentCount = getTree (compPowTree ends) s.1 := by
    let φ : (H.ConnectedComponent → Bool) → monoSet := fun g ↦
      ⟨fun v ↦ g (H.connectedComponentOf v (hHV ▸ mem_univ v)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he ↦ by
          have hlink : H.IsLink e (ends e).1 (ends e).2 := ⟨he, Or.inl ⟨rfl, rfl⟩⟩
          exact congrArg g (_root_.Graph.ConnectedComponent.eq_of_mem_of_mem
            (_root_.Graph.mem_vertexSet_connectedComponentOf_self _)
            ((_root_.Graph.mem_vertexSet_connectedComponentOf_iff _).mpr hlink.reachable.symm))⟩⟩
    have hbij : Bijective φ := ⟨fun g₁ g₂ hEq ↦ funext fun C ↦ by
        obtain ⟨v, hvC⟩ := C.property.nonempty
        rw [C.eq_connectedComponentOf hvC]; exact congrFun (congrArg Subtype.val hEq) v,
      fun ⟨f, hf⟩ ↦ by
        have hreach : ∀ {x y : Fin 6}, H.Walk x y → f x = f y := by
          intro x y p; induction p with
          | nil => rfl
          | @cons a b z d hd p' ih =>
            rcases hd.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ((Finset.mem_filter.mp hf).2 d hd.1).trans ih
            · exact ((Finset.mem_filter.mp hf).2 d hd.1).symm.trans ih
        refine ⟨fun C ↦ f C.property.nonempty.some, Subtype.ext (funext fun v ↦ ?_)⟩
        let C := H.connectedComponentOf v (hHV ▸ mem_univ v)
        have hr : H.Reachable C.property.nonempty.some v :=
          (C.property.connected.reachable C.property.nonempty.some_mem
            (_root_.Graph.mem_vertexSet_connectedComponentOf_self _)).mono C.property.le
        exact hreach (_root_.Graph.reachable_def.mp hr).2.some⟩
    have h1 : 2 ^ H.componentCount = monoSet.card := by
      rw [← Fintype.card_coe monoSet, ← Fintype.card_congr (Equiv.ofBijective φ hbij),
        Fintype.card_fun, Fintype.card_bool, H.componentCount_def, Nat.card_eq_fintype_card]
    have htree : getTree (compPowTree ends) s.1 =
        ∑ c : Fin 64, if isSubmask 10 s.1 (badEdgeMask ends c.1) then 1 else 0 := by
      rw [compPowTree, zeroTree_eq_ofFnTree 10,
        binFoldTree_addAtTree 6 10 (badEdgeMask ends) (fun c hc ↦ (hmask c hc).1),
        supersetSum_ofFnTree 10, getTree_ofFnTree 10 _ s.1 s.2, binSum_eq_sum_fin 10 1024 rfl]
      simp_rw [zero_add, binSum_eq_sum_fin 6 64 rfl]
      have hcomm : (∑ m : Fin 1024, if isSubmask 10 s.1 m.1 then
            ∑ c : Fin 64, (if m.1 = badEdgeMask ends c.1 then 1 else 0) else 0) =
          ∑ c : Fin 64, ∑ m : Fin 1024,
            if m = ⟨badEdgeMask ends c.1, (hmask c.1 c.2).1⟩ then
              (if isSubmask 10 s.1 (badEdgeMask ends c.1) then 1 else 0) else 0 := by
        rw [← Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hsm : isSubmask 10 s.1 m.1 = true
        · simp only [hsm, ↓reduceIte]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          by_cases hmEq : m.1 = badEdgeMask ends c.1
          · have hfin : m = ⟨badEdgeMask ends c.1, (hmask c.1 c.2).1⟩ := Fin.ext hmEq
            rw [ite_eq_left_iff.mpr fun h ↦ (h hmEq).elim,
              ite_eq_left_iff.mpr fun h ↦ (h hfin).elim, ← hmEq,
              ite_eq_left_iff.mpr fun h ↦ (h hsm).elim]
          · have hfin : m ≠ ⟨badEdgeMask ends c.1, (hmask c.1 c.2).1⟩ := fun h ↦
              hmEq (congrArg Fin.val h)
            rw [ite_eq_right_iff.mpr fun h ↦ (hmEq h).elim,
              ite_eq_right_iff.mpr fun h ↦ (hfin h).elim]
        · simp only [Bool.not_eq_true] at hsm; simp only [hsm, Bool.false_eq_true, ↓reduceIte]
          symm; refine Finset.sum_eq_zero fun c _ ↦ ?_
          split_ifs with hfin hsub
          · obtain rfl : m = ⟨badEdgeMask ends c.1, (hmask c.1 c.2).1⟩ := hfin
            simp [hsm] at hsub
          · rfl
          · rfl
      rw [hcomm]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [h1, htree, Finset.card_filter, ← Equiv.sum_comp (bitmaskEquivBoolFun 6)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hiff : (∀ e : Fin 10, bitAt s.1 e.1 = true →
        bitAt c.1 (ends e).1.1 = bitAt c.1 (ends e).2.1) ↔
        isSubmask 10 s.1 (badEdgeMask ends c.1) = true := by
      rw [isSubmask_eq_true]
      exact ⟨fun h i hi hs ↦ by
        rw [(hmask c.1 c.2).2 ⟨i, hi⟩, beq_iff_eq]; exact h ⟨i, hi⟩ hs,
        fun h e he ↦ beq_iff_eq.mp (((hmask c.1 c.2).2 e).symm.trans (h e.1 e.2 he))⟩
    simp only [bitmaskEquivBoolFun, Equiv.ofBijective_apply]; exact ite_one_zero_congr hiff
  have hcomp : H.componentCount = Nat.log2 (getTree (compPowTree ends) s.1) := by
    have := congrArg Nat.log2 hpow; rwa [Nat.log2_two_pow] at this
  have hVG : V(G).ncard = 6 := by
    change (Set.univ : Set (Fin 6)).ncard = 6; rw [ncard_univ, Nat.card_fin]
  have hres := H.cycleMatroid_rank_eq
  rw [G.vertexSet_restrict, G.cycleMatroid_restrict_eq_restrict_inter] at hres
  have hrk : (G.cycleMatroid ↾ (E(G) ∩ bitmaskSet s)).rank = G.cycleMatroid.rk (bitmaskSet s) := by
    rw [← Matroid.rk_ground, Matroid.restrict_ground_eq, Matroid.restrict_rk_eq _ Subset.rfl,
      inter_comm, ← G.cycleMatroid_ground, Matroid.rk_inter_ground]
  rw [← hrk, hres, hVG, hcomp]
private theorem ncard_bitmaskSet (s : Fin 1024) : (bitmaskSet s).ncard = popcount 10 s.1 := by
  classical
  rw [ncard_eq_toFinset_card _ (toFinite (bitmaskSet s)), show (toFinite (bitmaskSet s)).toFinset =
      Finset.univ.filter fun e : Fin 10 ↦ bitAt s.1 e.1 = true by ext e; simp [bitmaskSet],
    card_filter_univ_eq_countP, countP_bitAt_ten s.2]
/-- The cycle matroids of `grayGraph₁` and `grayGraph₂` are not isomorphic. -/
theorem isEmpty_grayGraph_cycleMatroid_iso :
    IsEmpty (grayGraph₁.cycleMatroid.Iso grayGraph₂.cycleMatroid) := by
  refine ⟨fun φ ↦ ?_⟩
  have hm1 := badEdgeMask_spec_of_binAll grayEndpoints₁ (by decide)
  have hm2 := badEdgeMask_spec_of_binAll grayEndpoints₂ (by decide)
  let s₀ : Fin 1024 := ⟨15, by decide⟩
  have hs₀_card : (bitmaskSet s₀).ncard = 4 := by rw [ncard_bitmaskSet]; decide
  have hs₀_rk : grayGraph₁.cycleMatroid.rk (bitmaskSet s₀) = 2 := by
    change (multigraphOfEndpoints grayEndpoints₁).cycleMatroid.rk _ = 2
    rw [cycleMatroid_rk_bitmaskSet _ hm1]; decide
  have hcompl_s₀ : grayGraph₁.cycleMatroid.E \ bitmaskSet s₀ = bitmaskSet ⟨1008, by decide⟩ := by
    rw [_root_.Graph.cycleMatroid_ground, grayGraph₁_edgeSet]
    ext e; simp only [mem_sdiff, mem_univ, true_and, bitmaskSet, Set.mem_ofPred_eq]
    fin_cases e <;> decide
  have hs₀_crk : grayGraph₁.cycleMatroid.rk (grayGraph₁.cycleMatroid.E \ bitmaskSet s₀) = 4 := by
    rw [hcompl_s₀]; change (multigraphOfEndpoints grayEndpoints₁).cycleMatroid.rk _ = 4
    rw [cycleMatroid_rk_bitmaskSet _ hm1]; decide
  obtain ⟨t, ht : bitmaskSet t = φ.image (bitmaskSet s₀)⟩ :=
    bitmaskEquivSet.surjective (φ.image (bitmaskSet s₀))
  have hsub1 : bitmaskSet s₀ ⊆ grayGraph₁.cycleMatroid.E := by
    rw [_root_.Graph.cycleMatroid_ground, grayGraph₁_edgeSet]; exact subset_univ _
  have hY_card : (bitmaskSet t).ncard = 4 := by rw [ht, φ.ncard_image hsub1, hs₀_card]
  have hY_rk : grayGraph₂.cycleMatroid.rk (bitmaskSet t) = 2 := by
    rw [ht, φ.rk_image hsub1, hs₀_rk]
  have hcompl_t : grayGraph₂.cycleMatroid.E \ bitmaskSet t =
      bitmaskSet ⟨1023 - t.1, by omega⟩ := by
    rw [_root_.Graph.cycleMatroid_ground, grayGraph₂_edgeSet]
    ext e; simp only [mem_sdiff, mem_univ, true_and, bitmaskSet, Set.mem_ofPred_eq]
    have hc := List.all_eq_true.mp ((binAll_eq_true 10 (fun u ↦
      (List.finRange 10).all fun i ↦ bitAt (1023 - u) i.1 == !bitAt u i.1)).mp (by decide)
      t.1 t.2) e (List.mem_finRange e)
    rw [beq_iff_eq] at hc; simp [hc]
  have hY_crk : grayGraph₂.cycleMatroid.rk (bitmaskSet ⟨1023 - t.1, by omega⟩) = 4 := by
    rw [← hcompl_t, ht, ← φ.image_ground, ← φ.image_sdiff, φ.rk_image sdiff_subset, hs₀_crk]
  rw [ncard_bitmaskSet] at hY_card
  change (multigraphOfEndpoints grayEndpoints₂).cycleMatroid.rk _ = 2 at hY_rk
  change (multigraphOfEndpoints grayEndpoints₂).cycleMatroid.rk _ = 4 at hY_crk
  rw [cycleMatroid_rk_bitmaskSet _ hm2] at hY_rk hY_crk
  have htree_check : appStrictTree (compPowTree grayEndpoints₂) (fun ct ↦ binAll 10 fun u ↦
      !((popcount 10 u == 4) && (6 - Nat.log2 (getTree ct u) == 2) &&
        (6 - Nat.log2 (getTree ct (1023 - u)) == 4))) = true := by decide
  rw [appStrictTree_eq] at htree_check
  have hno := (binAll_eq_true 10 _).mp htree_check t.1 t.2
  simp [hY_card, hY_rk, hY_crk] at hno
/-- M.C. Gray's two graphs `grayGraph₁` and `grayGraph₂` are not isomorphic as multigraphs. -/
theorem isEmpty_grayGraph_iso : IsEmpty (grayGraph₁.Iso grayGraph₂) :=
  ⟨fun f ↦ isEmpty_grayGraph_cycleMatroid_iso.false f.cycleMatroidIso⟩
private def whitneyBideg (ct : NatTree) (s : ℕ) : ℕ × ℕ :=
  let rk := 6 - Nat.log2 (getTree ct s)
  (5 - rk, popcount 10 s - rk)
private def whitneyTree (ends : Fin 10 → Fin 6 × Fin 6) : NatTree :=
  appStrictTree (compPowTree ends) fun ct ↦
    binFoldTree 10 (fun s wt ↦
      let p := whitneyBideg ct s
      addAtTree wt (11 * p.1 + p.2) 1) (zeroTree 7)
/-- M.C. Gray's two graphs `grayGraph₁` and `grayGraph₂` have equal graphic Whitney polynomials. -/
theorem grayGraph_whitneyPoly_eq : grayGraph₁.whitneyPoly = grayGraph₂.whitneyPoly := by
  have huniv : (Set.univ : Set (Fin 10)) = bitmaskSet ⟨1023, by decide⟩ := by
    ext e; simp only [mem_univ, bitmaskSet, Set.mem_ofPred_eq, true_iff]; fin_cases e <;> decide
  have hm1 := badEdgeMask_spec_of_binAll grayEndpoints₁ (by decide)
  have hm2 := badEdgeMask_spec_of_binAll grayEndpoints₂ (by decide)
  have hexpand : ∀ (ends : Fin 10 → Fin 6 × Fin 6),
      (∀ c < 64, badEdgeMask ends c < 1024 ∧ ∀ (i : Fin 10),
        bitAt (badEdgeMask ends c) i.1 = (bitAt c (ends i).1.1 == bitAt c (ends i).2.1)) →
      (multigraphOfEndpoints ends).cycleMatroid.rank = 5 →
      (multigraphOfEndpoints ends).whitneyPoly =
        ∑ ij : Fin 6 × Fin 11, getTree (whitneyTree ends) (11 * ij.1.1 + ij.2.1) •
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ ij.1.1 * MvPolynomial.X 1 ^ ij.2.1) :=
    fun ends hm hrkG ↦ by
    let G := multigraphOfEndpoints ends; have hE : E(G) = Set.univ := rfl
    set ct := compPowTree ends with hct
    have hsum1 : G.whitneyPoly = ∑ s : Fin 1024,
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ (whitneyBideg ct s.1).1 *
          MvPolynomial.X 1 ^ (whitneyBideg ct s.1).2 := by
      classical
      have hbij_sum : (∑ A ∈ (toFinite (𝒫 (Set.univ : Set (Fin 10)))).toFinset,
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ G.cycleMatroid.corank A *
            MvPolynomial.X 1 ^ G.cycleMatroid.nullity A) = ∑ s : Fin 1024,
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ G.cycleMatroid.corank (bitmaskEquivSet s) *
            MvPolynomial.X 1 ^ G.cycleMatroid.nullity (bitmaskEquivSet s) :=
        (Finset.sum_bij (fun (s : Fin 1024) _ ↦ bitmaskEquivSet s) (fun _ _ ↦ by simp)
          (fun _ _ _ _ h ↦ bitmaskEquivSet.injective h)
          (fun A _ ↦ ⟨bitmaskEquivSet.symm A, Finset.mem_univ _,
            bitmaskEquivSet.apply_symm_apply A⟩) (fun _ _ ↦ rfl)).symm
      rw [_root_.Graph.whitneyPoly_def, Matroid.whitneyPoly_eq_finsum_powerset,
        G.cycleMatroid_ground, hE,
        finsum_mem_eq_finite_toFinset_sum _ (toFinite (𝒫 (Set.univ : Set (Fin 10)))), hbij_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      change (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ G.cycleMatroid.corank (bitmaskSet s) *
          MvPolynomial.X 1 ^ G.cycleMatroid.nullity (bitmaskSet s) = _
      rw [Matroid.corank_def, Matroid.nullity_def, G.cycleMatroid_ground, hE, inter_univ, hrkG,
        cycleMatroid_rk_bitmaskSet _ hm, ncard_bitmaskSet, ← hct]; rfl
    rw [hsum1]
    have hbound : ∀ s < 1024,
        (whitneyBideg ct s).1 < 6 ∧ (whitneyBideg ct s).2 < 11 := fun s hs ↦ by
      have hc : popcount 10 s ≤ 10 := by
        rw [← countP_bitAt_ten hs]; exact List.countP_le_length.trans (by simp)
      dsimp [whitneyBideg]; omega
    let bidegFin (s : Fin 1024) : Fin 6 × Fin 11 :=
      (⟨(whitneyBideg ct s.1).1, (hbound s.1 s.2).1⟩,
        ⟨(whitneyBideg ct s.1).2, (hbound s.1 s.2).2⟩)
    rw [← Finset.univ.sum_fiberwise_of_maps_to (g := bidegFin) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    let S := Finset.univ.filter (fun s ↦ bidegFin s = ij)
    let mon : MvPolynomial (Fin 2) ℤ :=
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ ij.1.1 * MvPolynomial.X 1 ^ ij.2.1
    have h1 : (∑ s ∈ S, (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ (whitneyBideg ct s.1).1 *
        MvPolynomial.X 1 ^ (whitneyBideg ct s.1).2) = S.card • mon := by
      rw [← Finset.sum_const]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs' := (Finset.mem_filter.mp hs).2
      have hp1 : (whitneyBideg ct s.1).1 = ij.1.1 := congrArg (fun p ↦ p.1.1) hs'
      have hp2 : (whitneyBideg ct s.1).2 = ij.2.1 := congrArg (fun p ↦ p.2.1) hs'
      dsimp only [mon]; rw [hp1, hp2]
    have h2 : S.card = getTree (whitneyTree ends) (11 * ij.1.1 + ij.2.1) := by
      dsimp only [S]; rw [Finset.card_filter]
      have hidx_lt : ∀ s < 2 ^ 10,
          11 * (whitneyBideg ct s).1 + (whitneyBideg ct s).2 < 2 ^ 7 := fun s hs ↦ by
        obtain ⟨hb1, hb2⟩ := hbound s (by simpa using hs); omega
      rw [whitneyTree, appStrictTree_eq, ← hct, zeroTree_eq_ofFnTree 7,
        binFoldTree_addAtTree 10 7 _ hidx_lt,
        getTree_ofFnTree 7 _ _ (by have := ij.1.2; have := ij.2.2; omega), zero_add,
        binSum_eq_sum_fin 10 1024 rfl]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hiff : bidegFin s = ij ↔
          11 * ij.1.1 + ij.2.1 = 11 * (whitneyBideg ct s.1).1 + (whitneyBideg ct s.1).2 := by
        simp only [bidegFin, Prod.ext_iff, Fin.ext_iff]
        have := (hbound s.1 s.2).2; have := ij.2.2; omega
      exact ite_one_zero_congr hiff
    exact h1.trans (congrArg (fun n : ℕ ↦ n • mon) h2)
  have hrk1 : (multigraphOfEndpoints grayEndpoints₁).cycleMatroid.rank = 5 := by
    rw [← Matroid.rk_ground, _root_.Graph.cycleMatroid_ground]
    change (multigraphOfEndpoints grayEndpoints₁).cycleMatroid.rk Set.univ = 5
    rw [huniv, cycleMatroid_rk_bitmaskSet _ hm1]; decide
  have hrk2 : (multigraphOfEndpoints grayEndpoints₂).cycleMatroid.rank = 5 := by
    rw [← Matroid.rk_ground, _root_.Graph.cycleMatroid_ground]
    change (multigraphOfEndpoints grayEndpoints₂).cycleMatroid.rk Set.univ = 5
    rw [huniv, cycleMatroid_rk_bitmaskSet _ hm2]; decide
  change (multigraphOfEndpoints grayEndpoints₁).whitneyPoly =
    (multigraphOfEndpoints grayEndpoints₂).whitneyPoly
  rw [hexpand grayEndpoints₁ hm1 hrk1, hexpand grayEndpoints₂ hm2 hrk2,
    (by decide : whitneyTree grayEndpoints₁ = whitneyTree grayEndpoints₂)]
/-- M.C. Gray's two graphs `grayGraph₁` and `grayGraph₂` are Tutte equivalent. -/
theorem grayGraph_tuttePoly_eq : grayGraph₁.tuttePoly = grayGraph₂.tuttePoly := by
  rw [grayGraph₁.tuttePoly_eq_aeval_whitneyPoly, grayGraph₂.tuttePoly_eq_aeval_whitneyPoly,
    grayGraph_whitneyPoly_eq]
private def symATNatSum (ends : Fin 10 → Fin 6 × Fin 6) : ℕ :=
  appStrictTree (ofFnTree 6 fun c ↦ popcount 10 (badEdgeMask ends c)) fun bc ↦
    xorTripleSum (forceTree (mapTree (4 ^ ·) bc)) (forceTree (mapTree (4 ^ ·) bc))
      (forceTree (mapTree (9 ^ ·) bc))
private theorem scaled_symAshkinTellerPartition_log_two_three (ends : Fin 10 → Fin 6 × Fin 6)
    (hm : ∀ c < 64, badEdgeMask ends c < 1024 ∧ ∀ (i : Fin 10),
      bitAt (badEdgeMask ends c) i.1 = (bitAt c (ends i).1.1 == bitAt c (ends i).2.1)) :
    ((2 ^ 20 * 3 ^ 10 : ℕ) : ℝ) *
        symAshkinTellerPartition (multigraphOfEndpoints ends) (Real.log 2) (Real.log 3) =
      (symATNatSum ends : ℝ) := by
  classical
  let G := multigraphOfEndpoints ends
  have hEcard : E(G).ncard = 10 := by
    change (Set.univ : Set (Fin 10)).ncard = 10; rw [ncard_univ, Nat.card_fin]
  have hscale : ((2 ^ 20 * 3 ^ 10 : ℕ) : ℝ) *
      Real.exp (-(2 * Real.log 2 + Real.log 3) * (E(G).ncard : ℝ)) = 1 := by
    rw [hEcard, Nat.cast_ofNat, show -(2 * Real.log 2 + Real.log 3) * (10 : ℝ) =
        -((20 : ℕ) * Real.log 2 + (10 : ℕ) * Real.log 3) by push_cast; ring,
      Real.exp_neg, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by norm_num), Real.exp_log (by norm_num)]; norm_num
  rw [symAshkinTellerPartition_eq_finsum_badEdges (G := G) (Real.log 2) (Real.log 3),
    ← mul_assoc, hscale, one_mul]
  let _ : Fintype V(G) := Fintype.ofFinite V(G); simp only [finsum_eq_sum_of_fintype]
  let spinEquiv : Fin 64 ≃ (V(G) → ℤˣ) :=
    (bitmaskEquivBoolFun 6).trans
      { toFun := fun f v ↦ if f v.1 then -1 else 1
        invFun := fun σ i ↦ decide (σ ⟨i, mem_univ i⟩ = -1)
        left_inv := fun f ↦ funext fun i ↦ by cases h : f i <;> simp [h]
        right_inv := fun σ ↦ funext fun v ↦ by
          rcases Int.units_eq_one_or (σ v) with h | h <;> simp [h] }
  let badFn (c : ℕ) : ℕ := popcount 10 (badEdgeMask ends c)
  have hbad : ∀ s : Fin 64, (G.badEdges (spinEquiv s)).ncard = badFn s.1 := fun s ↦ by
    have hsub : (toFinite (G.badEdges (spinEquiv s))).toFinset =
        Finset.univ.filter fun e : Fin 10 ↦ bitAt (badEdgeMask ends s.1) e.1 = true := by
      ext e; have hlink : G.IsLink e (ends e).1 (ends e).2 := Or.inl ⟨rfl, rfl⟩
      simp only [Finite.mem_toFinset, hlink.mem_badEdges_iff, Finset.mem_filter, Finset.mem_univ,
        true_and, spinEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, bitmaskEquivBoolFun,
        Equiv.ofBijective_apply, (hm s.1 s.2).2 e, beq_iff_eq]
      by_cases h1 : bitAt s.1 (ends e).1.1 = true <;>
        by_cases h2 : bitAt s.1 (ends e).2.1 = true <;> simp [h1, h2]
    rw [ncard_eq_toFinset_card _ (toFinite _), hsub, card_filter_univ_eq_countP,
      countP_bitAt_ten (hm s.1 s.2).1]
  have hmul : ∀ s t : Fin 64, spinEquiv s * spinEquiv t =
      spinEquiv ⟨xorN 6 s.1 t.1, xorN_lt 6 s.1 t.1⟩ := fun s t ↦ by
    ext v; simp only [Pi.mul_apply, spinEquiv, Equiv.trans_apply, Equiv.coe_fn_mk,
      bitmaskEquivBoolFun, Equiv.ofBijective_apply, bitAt_xorN 6 s.1 t.1 v.1.1 v.1.2]
    by_cases h1 : bitAt s.1 v.1.1 = true <;>
      by_cases h2 : bitAt t.1 v.1.1 = true <;> simp [h1, h2]
  rw [← Equiv.sum_comp spinEquiv]; simp_rw [← Equiv.sum_comp spinEquiv, hmul, hbad]
  have hterm : ∀ s t : Fin 64, Real.exp (2 * Real.log 2 * (badFn s.1 : ℝ) +
      2 * Real.log 2 * (badFn t.1 : ℝ) + 2 * Real.log 3 * (badFn (xorN 6 s.1 t.1) : ℝ)) =
      ((4 ^ badFn s.1 * 4 ^ badFn t.1 * 9 ^ badFn (xorN 6 s.1 t.1) : ℕ) : ℝ) := fun s t ↦ by
    rw [← pow_add, show 2 * Real.log 2 * (badFn s.1 : ℝ) + 2 * Real.log 2 * (badFn t.1 : ℝ) +
          2 * Real.log 3 * (badFn (xorN 6 s.1 t.1) : ℝ) = ((2 * (badFn s.1 + badFn t.1) : ℕ) *
            Real.log 2) + ((2 * badFn (xorN 6 s.1 t.1) : ℕ) * Real.log 3) by push_cast; ring,
      Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num),
      Real.exp_log (by norm_num), pow_mul, pow_mul]; norm_num
  have hnat : symATNatSum ends =
      ∑ s : Fin 64, ∑ t : Fin 64, 4 ^ badFn s.1 * 4 ^ badFn t.1 * 9 ^ badFn (xorN 6 s.1 t.1) := by
    rw [symATNatSum, appStrictTree_eq, forceTree_eq, forceTree_eq, mapTree_ofFnTree,
      mapTree_ofFnTree, xorTripleSum_ofFnTree 6, binSum_eq_sum_fin 6 64 rfl]
    exact Finset.sum_congr rfl fun s _ ↦ binSum_eq_sum_fin 6 64 rfl _
  simp_rw [hterm]; rw [hnat]; push_cast; rfl
/-- Direct evaluation at $(K, K') = (\log 2, \log 3)$ separates `grayGraph₁` and `grayGraph₂`. -/
theorem symAshkinTellerPartition_grayGraph_ne :
    symAshkinTellerPartition grayGraph₁ (Real.log 2) (Real.log 3) ≠
      symAshkinTellerPartition grayGraph₂ (Real.log 2) (Real.log 3) := by
  intro hEq
  have hm1 := badEdgeMask_spec_of_binAll grayEndpoints₁ (by decide)
  have hm2 := badEdgeMask_spec_of_binAll grayEndpoints₂ (by decide)
  have hscaled : ((2 ^ 20 * 3 ^ 10 : ℕ) : ℝ) *
      symAshkinTellerPartition (multigraphOfEndpoints grayEndpoints₁) (Real.log 2) (Real.log 3) =
      ((2 ^ 20 * 3 ^ 10 : ℕ) : ℝ) *
        symAshkinTellerPartition (multigraphOfEndpoints grayEndpoints₂) (Real.log 2) (Real.log 3) :=
    congrArg (((2 ^ 20 * 3 ^ 10 : ℕ) : ℝ) * ·) hEq
  rw [scaled_symAshkinTellerPartition_log_two_three grayEndpoints₁ hm1,
    scaled_symAshkinTellerPartition_log_two_three grayEndpoints₂ hm2] at hscaled
  exact (by decide : symATNatSum grayEndpoints₁ ≠ symATNatSum grayEndpoints₂)
    (Nat.cast_injective hscaled)
/-- `symAshkinTellerPartition` is not a specialization of `_root_.Graph.tuttePoly`. -/
theorem not_exists_tuttePoly_specialization_symAshkinTeller :
    ¬ ∃ Φ : MvPolynomial (Fin 2) ℤ → ℝ, ∀ G : _root_.Graph (Fin 6) (Fin 10),
        symAshkinTellerPartition G (Real.log 2) (Real.log 3) = Φ G.tuttePoly := by
  rintro ⟨Φ, hΦ⟩
  exact symAshkinTellerPartition_grayGraph_ne
    ((hΦ grayGraph₁).trans (grayGraph_tuttePoly_eq ▸ (hΦ grayGraph₂).symm))

end GrayGraphs

/-! ### 3. $\lambda$-Tutte–Whitney Representation and Binary-Function Reduction (Section 5.2) -/

section LambdaTutteWhitneyReduction
variable {α β : Type*}
/-- Binary-function extension of the symmetric Ashkin–Teller partition function on `E : Set β`. -/
noncomputable def binarySymAshkinTeller (E : Set β) (f : Set β → ℝ) (K K' : ℝ) : ℝ :=
  Real.exp ((2 * K + K') * (E.ncard : ℝ)) * ∑ᶠ A ∈ 𝒫 E, ∑ᶠ B ∈ 𝒫 E,
    f A * f B * Real.exp (-2 * K * ((A.ncard : ℝ) + (B.ncard : ℝ)) - 2 * K' * ((A ∆ B).ncard : ℝ))
/-- Unfolded definition of `binarySymAshkinTeller`. -/
theorem binarySymAshkinTeller_def (E : Set β) (f : Set β → ℝ) (K K' : ℝ) :
    binarySymAshkinTeller E f K K' = Real.exp ((2 * K + K') * (E.ncard : ℝ)) *
      ∑ᶠ A ∈ 𝒫 E, ∑ᶠ B ∈ 𝒫 E, f A * f B *
        Real.exp (-2 * K * ((A.ncard : ℝ) + (B.ncard : ℝ)) - 2 * K' * ((A ∆ B).ncard : ℝ)) := by rfl
private theorem goodEdges_mul_eq_symmDiff (G : _root_.Graph α β) (σ τ : V(G) → ℤˣ) :
    G.goodEdges (σ * τ) = G.goodEdges σ ∆ G.goodEdges τ := by
  ext e; by_cases he : e ∈ E(G)
  · obtain ⟨x, y, h⟩ := G.exists_isLink_of_mem_edgeSet he
    simp only [mem_symmDiff, h.mem_goodEdges_iff, Pi.mul_apply]
    rcases Int.units_eq_one_or (σ ⟨x, h.left_mem⟩) with h1 | h1 <;>
      rcases Int.units_eq_one_or (σ ⟨y, h.right_mem⟩) with h2 | h2 <;>
      rcases Int.units_eq_one_or (τ ⟨x, h.left_mem⟩) with h3 | h3 <;>
      rcases Int.units_eq_one_or (τ ⟨y, h.right_mem⟩) with h4 | h4 <;> simp [h1, h2, h3, h4]
  · refine iff_of_false (fun h ↦ he (G.goodEdges_subset_edgeSet _ h)) ?_
    rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact he (G.goodEdges_subset_edgeSet _ h)
private theorem goodEdges_eq_edgeCut (G : _root_.Graph α β) (σ : V(G) → ℤˣ) :
    G.goodEdges σ = G.edgeCut {x ∈ V(G) | ∃ hx : x ∈ V(G), σ ⟨x, hx⟩ = -1} := by
  ext e; by_cases he : e ∈ E(G)
  · obtain ⟨x, y, h⟩ := G.exists_isLink_of_mem_edgeSet he
    rw [h.mem_goodEdges_iff, h.mem_edgeCut_iff]
    simp only [Set.mem_ofPred_eq, h.left_mem, h.right_mem, exists_true_left, true_and]
    rcases Int.units_eq_one_or (σ ⟨x, h.left_mem⟩) with hx | hx <;>
      rcases Int.units_eq_one_or (σ ⟨y, h.right_mem⟩) with hy | hy <;> simp [hx, hy]
  · exact iff_of_false (fun h ↦ he (G.goodEdges_subset_edgeSet _ h))
      fun h ↦ he (G.edgeCut_subset_edgeSet h)
private theorem card_goodEdges_fiber (G : _root_.Graph α β) [Fintype V(G)] [DecidableEq V(G)]
    [Finite E(G)] {A : Set β} [DecidablePred fun σ : V(G) → ℤˣ ↦ G.goodEdges σ = A]
    (hAE : A ⊆ E(G)) : ((Finset.univ.filter fun σ : V(G) → ℤˣ ↦ G.goodEdges σ = A).card : ℝ) =
      (2 : ℝ) ^ G.componentCount * Graph.graphicRealBinaryFun G A := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  by_cases hco : Graph.edgeCharVec E(G) A ∈ Graph.cocircuitSpace G
  · rw [Graph.graphicRealBinaryFun_of_mem hAE hco, mul_one]
    obtain ⟨S, -, rfl⟩ := (Graph.mem_cocircuitSpace_iff_exists_edgeCut hAE).mp hco
    let σ₀ : V(G) → ℤˣ := fun v ↦ if v.1 ∈ S then -1 else 1
    have hσ₀ : G.goodEdges σ₀ = G.edgeCut S := by
      rw [goodEdges_eq_edgeCut]; ext e; by_cases he : e ∈ E(G)
      · obtain ⟨x, y, h⟩ := G.exists_isLink_of_mem_edgeSet he
        rw [h.mem_edgeCut_iff, h.mem_edgeCut_iff]
        by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S <;>
          simp [σ₀, hxS, hyS, h.left_mem, h.right_mem]
      · exact iff_of_false (fun h ↦ he (G.edgeCut_subset_edgeSet h))
          (fun h ↦ he (G.edgeCut_subset_edgeSet h))
    let φ : (G.ConnectedComponent → ℤˣ) → {μ : V(G) → ℤˣ // G.goodEdges μ = ∅} := fun g ↦
      ⟨fun v ↦ g (G.connectedComponentOf v.1 v.2), eq_empty_of_forall_notMem fun e he ↦ by
        obtain ⟨x, y, h⟩ := G.exists_isLink_of_mem_edgeSet (G.goodEdges_subset_edgeSet _ he)
        exact h.mem_goodEdges_iff.mp he (congrArg g
          (_root_.Graph.ConnectedComponent.eq_of_mem_of_mem
            (_root_.Graph.mem_vertexSet_connectedComponentOf_self _)
            ((_root_.Graph.mem_vertexSet_connectedComponentOf_iff _).mpr h.reachable.symm)))⟩
    have hbij : Bijective φ := ⟨fun g₁ g₂ hEq ↦ funext fun C ↦ by
        obtain ⟨v, hvC⟩ := C.property.nonempty; rw [C.eq_connectedComponentOf hvC]
        exact congrFun (congrArg Subtype.val hEq) ⟨v, C.property.le.vertexSet_mono hvC⟩,
      fun ⟨μ, hμ⟩ ↦ by
        have hreach : ∀ {x y : α}, G.Walk x y → ∀ (hx : x ∈ V(G)) (hy : y ∈ V(G)),
            μ ⟨x, hx⟩ = μ ⟨y, hy⟩ := by
          intro x y p; induction p with
          | nil => intros; rfl
          | @cons _ _ _ d hd _ ih =>
            exact fun _ hz ↦ (not_ne_iff.mp (mt hd.mem_goodEdges_iff.mpr
              (hμ ▸ notMem_empty d))).trans (ih hd.right_mem hz)
        refine ⟨fun C ↦ μ ⟨C.property.nonempty.some,
            C.property.le.vertexSet_mono C.property.nonempty.some_mem⟩,
          Subtype.ext (funext fun v ↦ ?_)⟩
        let C := G.connectedComponentOf v.1 v.2
        have hr : G.Reachable C.property.nonempty.some v.1 :=
          (C.property.connected.reachable C.property.nonempty.some_mem
            (_root_.Graph.mem_vertexSet_connectedComponentOf_self v.2)).mono C.property.le
        exact hreach (_root_.Graph.reachable_def.mp hr).2.some
          (C.property.le.vertexSet_mono C.property.nonempty.some_mem) v.2⟩
    have hker : (Finset.univ.filter fun μ : V(G) → ℤˣ ↦ G.goodEdges μ = ∅).card =
        2 ^ G.componentCount := by
      rw [← Fintype.card_subtype, ← Fintype.card_congr (Equiv.ofBijective φ hbij), Fintype.card_fun,
        (by decide : Fintype.card ℤˣ = 2), G.componentCount_def, Nat.card_eq_fintype_card]
    have hshift : (Finset.univ.filter fun σ : V(G) → ℤˣ ↦ G.goodEdges σ = G.edgeCut S).card =
        (Finset.univ.filter fun μ : V(G) → ℤˣ ↦ G.goodEdges μ = ∅).card :=
      Finset.card_bij (fun σ _ ↦ σ * σ₀) (fun σ hσ ↦ by
        rw [Finset.mem_filter] at hσ ⊢; rw [goodEdges_mul_eq_symmDiff, hσ.2, hσ₀, symmDiff_self]
        exact ⟨Finset.mem_univ _, rfl⟩) (fun _ _ _ _ ↦ mul_right_cancel) (fun μ hμ ↦ ⟨μ * σ₀, by
          rw [Finset.mem_filter] at hμ ⊢; rw [goodEdges_mul_eq_symmDiff, hμ.2, hσ₀,
            show (∅ : Set β) ∆ G.edgeCut S = G.edgeCut S by ext e; simp [mem_symmDiff]]
          exact ⟨Finset.mem_univ _, rfl⟩,
          by ext v; simp only [Pi.mul_apply, mul_assoc]
             rcases Int.units_eq_one_or (σ₀ v) with h | h <;> simp [h]⟩)
    rw [Finset.filter_congr_decidable, hshift, hker]; norm_cast
  · rw [Graph.graphicRealBinaryFun_of_notMem (fun h ↦ hco h.2), mul_zero, Nat.cast_eq_zero,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun σ _ hEq ↦ hco ((Graph.mem_cocircuitSpace_iff_exists_edgeCut hAE).mpr
      ⟨{x ∈ V(G) | ∃ hx : x ∈ V(G), σ ⟨x, hx⟩ = -1}, fun _ h ↦ h.1,
        hEq.symm.trans (goodEdges_eq_edgeCut G σ)⟩)
/-- Cocircuit-space factorization: `symAshkinTellerPartition G K K'` equals `4 ^ G.componentCount`
times `binarySymAshkinTeller E(G) (Graph.graphicRealBinaryFun G) K K'`. -/
theorem symAshkinTellerPartition_eq_four_pow_mul_binarySymAshkinTeller (G : _root_.Graph α β)
    [Finite V(G)] [Finite E(G)] (K K' : ℝ) : symAshkinTellerPartition G K K' =
      (4 : ℝ) ^ G.componentCount *
        binarySymAshkinTeller E(G) (Graph.graphicRealBinaryFun G) K K' := by
  classical
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  have hP : (𝒫 E(G)).Finite := (Set.toFinite E(G)).powerset
  rw [symAshkinTellerPartition_def, binarySymAshkinTeller_def,
    mul_left_comm ((4 : ℝ) ^ G.componentCount) (Real.exp ((2 * K + K') * (E(G).ncard : ℝ))) _]
  congr 1; simp only [finsum_eq_sum_of_fintype]
  rw [finsum_mem_eq_finite_toFinset_sum _ hP]; simp_rw [finsum_mem_eq_finite_toFinset_sum _ hP]
  have hmaps : ∀ σ : V(G) → ℤˣ, σ ∈ (Finset.univ : Finset (V(G) → ℤˣ)) →
      G.goodEdges σ ∈ hP.toFinset := fun σ _ ↦ hP.mem_toFinset.mpr (G.goodEdges_subset_edgeSet σ)
  rw [← Finset.univ.sum_fiberwise_of_maps_to hmaps]; simp_rw [goodEdges_mul_eq_symmDiff]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hconst : ∀ σ ∈ Finset.univ.filter (fun σ : V(G) → ℤˣ ↦ G.goodEdges σ = A),
      (∑ τ : V(G) → ℤˣ, Real.exp (-2 * K * ((G.goodEdges σ).ncard : ℝ) -
        2 * K * ((G.goodEdges τ).ncard : ℝ) -
          2 * K' * ((G.goodEdges σ ∆ G.goodEdges τ).ncard : ℝ))) =
      ∑ B ∈ hP.toFinset, ((Finset.univ.filter fun τ : V(G) → ℤˣ ↦ G.goodEdges τ = B).card : ℝ) *
        Real.exp (-2 * K * ((A.ncard : ℝ) + (B.ncard : ℝ)) - 2 * K' * ((A ∆ B).ncard : ℝ)) := by
    intro σ hσ; rw [(Finset.mem_filter.mp hσ).2, ← Finset.univ.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun B _ ↦ ?_; rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun τ hτ ↦ by rw [(Finset.mem_filter.mp hτ).2]; congr 1; ring
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    card_goodEdges_fiber G (hP.mem_toFinset.mp hA), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  rw [card_goodEdges_fiber G (hP.mem_toFinset.mp hB),
    show (4 : ℝ) ^ G.componentCount = (2 : ℝ) ^ G.componentCount * (2 : ℝ) ^ G.componentCount by
      rw [← mul_pow]; norm_num]; ring
private theorem ncard_inter_insert_of_notMem {U T : Set β} {b : β} [Decidable (b ∈ U)]
    (hT : T.Finite) (hbT : b ∉ T) :
    (U ∩ insert b T).ncard = (U ∩ T).ncard + if b ∈ U then 1 else 0 := by
  by_cases hb : b ∈ U
  · have hEq : U ∩ insert b T = insert b (U ∩ T) := by
      ext x; simp only [mem_inter_iff, mem_insert_iff]
      exact ⟨fun ⟨hxU, h⟩ ↦ h.elim Or.inl fun hxT ↦ Or.inr ⟨hxU, hxT⟩,
        fun h ↦ h.elim (fun hxb ↦ ⟨hxb ▸ hb, Or.inl hxb⟩) fun ⟨hxU, hxT⟩ ↦ ⟨hxU, Or.inr hxT⟩⟩
    rw [hEq, ncard_insert_of_notMem (fun h : b ∈ U ∩ T ↦ hbT h.2) (hT.subset inter_subset_right),
      ite_eq_left_iff.mpr fun h ↦ (h hb).elim]
  · have hEq : U ∩ insert b T = U ∩ T := by
      ext x; simp only [mem_inter_iff, mem_insert_iff]
      exact ⟨fun ⟨hxU, h⟩ ↦ ⟨hxU, h.resolve_left fun hxb ↦ hb (hxb ▸ hxU)⟩,
        fun ⟨hxU, hxT⟩ ↦ ⟨hxU, Or.inr hxT⟩⟩
    rw [hEq, ite_eq_right_iff.mpr fun h ↦ (hb h).elim, add_zero]
private theorem ncard_insert_sdiff_of_notMem {U T : Set β} {b : β} [Decidable (b ∈ U)]
    (hT : T.Finite) (hbT : b ∉ T) :
    (insert b T \ U).ncard = (T \ U).ncard + if b ∈ U then 0 else 1 := by
  classical
  have h1 : insert b T \ U = Uᶜ ∩ insert b T := by ext x; simp [mem_sdiff, and_comm]
  have h2 : T \ U = Uᶜ ∩ T := by ext x; simp [mem_sdiff, and_comm]
  rw [h1, h2, ncard_inter_insert_of_notMem hT hbT]; by_cases hb : b ∈ U <;> simp [hb]
private theorem sum_powerset_lambda_sq_eq {E : Set β} (hE : E.Finite) (A B : Set β)
    (lam d y α₀ α₁ α₂ : ℂ) (h0 : (1 + d) ^ 2 + y = α₀)
    (h1 : lam * (1 + d) ^ 2 + y * d = α₁) (h2 : lam ^ 2 * (1 + d) ^ 2 + y * d ^ 2 = α₂) :
    (∑ X ∈ hE.powerset.toFinset, (1 + d) ^ (2 * (E \ X).ncard) *
        lam ^ (((A ∩ E) \ X).ncard + ((B ∩ E) \ X).ncard) *
        d ^ ((A ∩ E ∩ X).ncard + (B ∩ E ∩ X).ncard) * y ^ X.ncard) =
      α₀ ^ (E \ (A ∪ B)).ncard * α₁ ^ ((A ∆ B) ∩ E).ncard * α₂ ^ ((A ∩ B) ∩ E).ncard := by
  classical
  induction E, hE using Set.Finite.induction_on with
  | empty => simp
  | @insert b T hbT hT ih =>
    have hsplit (g : Set β → ℂ) : ∑ X ∈ (hT.insert b).powerset.toFinset, g X =
        (∑ X ∈ hT.powerset.toFinset, g X) + ∑ X ∈ hT.powerset.toFinset, g (insert b X) := by
      rw [← finsum_mem_eq_finite_toFinset_sum _ (hT.insert b).powerset, powerset_insert,
        finsum_mem_union (disjoint_powerset_insert hbT) hT.powerset (hT.powerset.image (insert b)),
        finsum_mem_image (powerset_insert_injOn hbT),
        finsum_mem_eq_finite_toFinset_sum _ hT.powerset,
        finsum_mem_eq_finite_toFinset_sum _ hT.powerset]
    let fac : ℂ := (1 + d) ^ 2 * lam ^ ((if b ∈ A then 1 else 0) + (if b ∈ B then 1 else 0)) +
      y * d ^ ((if b ∈ A then 1 else 0) + (if b ∈ B then 1 else 0))
    have hlhs : ∑ X ∈ (hT.insert b).powerset.toFinset, (1 + d) ^ (2 * (insert b T \ X).ncard) *
          lam ^ (((A ∩ insert b T) \ X).ncard + ((B ∩ insert b T) \ X).ncard) *
          d ^ ((A ∩ insert b T ∩ X).ncard + (B ∩ insert b T ∩ X).ncard) * y ^ X.ncard =
        (∑ X ∈ hT.powerset.toFinset, (1 + d) ^ (2 * (T \ X).ncard) *
          lam ^ (((A ∩ T) \ X).ncard + ((B ∩ T) \ X).ncard) *
          d ^ ((A ∩ T ∩ X).ncard + (B ∩ T ∩ X).ncard) * y ^ X.ncard) * fac := by
      rw [hsplit, ← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun X hX ↦ ?_
      have hXT := hT.powerset.mem_toFinset.mp hX; have hbX : b ∉ X := fun h ↦ hbT (hXT h)
      have hisd : insert b T \ insert b X = T \ X := by
        ext x; simp only [mem_sdiff, mem_insert_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left (not_or.mp h2).1, (not_or.mp h2).2⟩,
          fun ⟨ht, hx⟩ ↦ ⟨Or.inr ht, not_or.mpr ⟨fun hxb ↦ hbT (hxb ▸ ht), hx⟩⟩⟩
      have hcomm_sd (S W : Set β) : (S ∩ W) \ X = (S \ X) ∩ W := by
        ext x; simp only [mem_sdiff, mem_inter_iff]; exact and_right_comm
      have hs (S : Set β) :
          ((S ∩ insert b T) \ X).ncard = ((S ∩ T) \ X).ncard + if b ∈ S then 1 else 0 := by
        rw [hcomm_sd S (insert b T), hcomm_sd S T, ncard_inter_insert_of_notMem hT hbT]
        by_cases hbS : b ∈ S <;> simp [hbS, hbX]
      have hsd2 (S : Set β) : (S ∩ insert b T) \ insert b X = (S ∩ T) \ X := by
        have ha (U V W : Set β) : (U ∩ V) \ W = U ∩ (V \ W) := by ext x; exact and_assoc
        rw [ha, hisd, ← ha]
      have hi1 (S : Set β) : S ∩ insert b T ∩ X = S ∩ T ∩ X := by
        rw [inter_assoc S, inter_eq_self_of_subset_right (hXT.trans (subset_insert b T)),
          inter_assoc S T X, inter_eq_self_of_subset_right hXT]
      have hi2 (S : Set β) :
          (S ∩ insert b T ∩ insert b X).ncard = (S ∩ T ∩ X).ncard + if b ∈ S then 1 else 0 := by
        rw [inter_assoc S, inter_eq_self_of_subset_right (insert_subset_insert hXT),
          inter_assoc S T X, inter_eq_self_of_subset_right hXT,
          ncard_inter_insert_of_notMem (hT.subset hXT) hbX]
      have hTX : (insert b T \ X).ncard = (T \ X).ncard + 1 := by
        rw [ncard_insert_sdiff_of_notMem hT hbT, ite_eq_right_iff.mpr fun h ↦ (hbX h).elim]
      rw [hTX, hisd, hs A, hs B, hsd2 A, hsd2 B, hi1 A, hi1 B, hi2 A, hi2 B,
        ncard_insert_of_notMem hbX (hT.subset hXT), Nat.mul_add]
      dsimp [fac]; simp only [pow_add, pow_one, mul_add]; ring
    rw [hlhs, ih, ncard_insert_sdiff_of_notMem hT hbT, ncard_inter_insert_of_notMem hT hbT,
      ncard_inter_insert_of_notMem hT hbT]
    by_cases hbA : b ∈ A <;> by_cases hbB : b ∈ B <;>
      simp only [hbA, hbB, mem_union, mem_symmDiff, mem_inter_iff, not_true_eq_false,
        not_false_eq_true, or_self, or_true, true_or, and_self, and_false, false_and, ↓reduceIte,
        add_zero, zero_add, pow_add, pow_one, fac, ← h0, ← h1, ← h2] <;> ring
private theorem hyperbola_two_mul_partSum_sq {E : Set β} [Finite E] (f : Set β → ℂ)
    (lam y α₀ a b : ℂ) (hZE : Graph.lambdaPartSum E f lam E ≠ 0)
    (h0 : (1 + Graph.dualLambda lam) ^ 2 + y = α₀)
    (h1 : lam * (1 + Graph.dualLambda lam) ^ 2 + y * Graph.dualLambda lam = a * b * α₀)
    (h2 : lam ^ 2 * (1 + Graph.dualLambda lam) ^ 2 + y * (Graph.dualLambda lam) ^ 2 = a ^ 2 * α₀) :
    Graph.lambdaPartSum E f lam E ^ 2 * Graph.hyperbolaLambdaTutteWhitney E f lam 2 y =
      α₀ ^ E.ncard * ∑ᶠ A ∈ 𝒫 E, ∑ᶠ B ∈ 𝒫 E,
        f A * f B * a ^ (A.ncard + B.ncard) * b ^ (A ∆ B).ncard := by
  classical
  have hE : E.Finite := Set.toFinite E
  rw [Graph.hyperbolaLambdaTutteWhitney_def, finsum_mem_eq_finite_toFinset_sum _ hE.powerset,
    finsum_mem_eq_finite_toFinset_sum _ hE.powerset, Finset.mul_sum, Finset.mul_sum]
  simp_rw [finsum_mem_eq_finite_toFinset_sum _ hE.powerset]
  have hcancel : ∀ X ∈ hE.powerset.toFinset, Graph.lambdaPartSum E f lam E ^ 2 *
        (((1 + Graph.dualLambda lam) ^ (E \ X).ncard *
          Graph.lambdaPartSum E f lam X / Graph.lambdaPartSum E f lam E) ^ 2 * y ^ X.ncard) =
      (1 + Graph.dualLambda lam) ^ (2 * (E \ X).ncard) *
        Graph.lambdaPartSum E f lam X ^ 2 * y ^ X.ncard := fun X _ ↦ by
    rw [div_pow, mul_pow, ← pow_mul, Nat.mul_comm _ 2]; field_simp [hZE]
  rw [Finset.sum_congr rfl hcancel]
  have hexpZ : ∀ X ∈ hE.powerset.toFinset, (1 + Graph.dualLambda lam) ^ (2 * (E \ X).ncard) *
        Graph.lambdaPartSum E f lam X ^ 2 * y ^ X.ncard =
      ∑ A ∈ hE.powerset.toFinset, ∑ B ∈ hE.powerset.toFinset, f A * f B *
        ((1 + Graph.dualLambda lam) ^ (2 * (E \ X).ncard) *
          lam ^ (((A ∩ E) \ X).ncard + ((B ∩ E) \ X).ncard) *
          (Graph.dualLambda lam) ^ ((A ∩ E ∩ X).ncard + (B ∩ E ∩ X).ncard) * y ^ X.ncard) := by
    intro X _; rw [Graph.lambdaPartSum_def, finsum_mem_eq_finite_toFinset_sum _ hE.powerset, sq,
      Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun A hA ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun B hB ↦ ?_
    rw [inter_eq_self_of_subset_left (hE.powerset.mem_toFinset.mp hA),
      inter_eq_self_of_subset_left (hE.powerset.mem_toFinset.mp hB), pow_add, pow_add]; ring
  rw [Finset.sum_congr rfl hexpZ, Finset.sum_comm]; refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun B hB ↦ ?_
  have hAE := hE.powerset.mem_toFinset.mp hA; have hBE := hE.powerset.mem_toFinset.mp hB
  rw [← Finset.mul_sum, sum_powerset_lambda_sq_eq hE A B lam (Graph.dualLambda lam) y α₀
      (a * b * α₀) (a ^ 2 * α₀) h0 h1 h2,
    inter_eq_self_of_subset_left (symmDiff_subset_union.trans (union_subset hAE hBE)),
    inter_eq_self_of_subset_left (inter_subset_left.trans hAE)]
  have hdisj_sd : Disjoint (A ∆ B) (A ∩ B) :=
    disjoint_left.mpr fun x hx hab ↦ by simp [mem_symmDiff, hab.1, hab.2] at hx
  have hunion_card : (E \ (A ∪ B)).ncard + (A ∆ B).ncard + (A ∩ B).ncard = E.ncard := by
    rw [add_assoc, ← ncard_union_eq hdisj_sd
        (hE.subset (symmDiff_subset_union.trans (union_subset hAE hBE)))
        (hE.subset (inter_subset_left.trans hAE)),
      show (A ∆ B) ∪ (A ∩ B) = A ∪ B by
        ext x; by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB],
      ← ncard_union_eq disjoint_sdiff_left hE.sdiff
        (hE.subset (union_subset hAE hBE)), sdiff_union_of_subset (union_subset hAE hBE)]
  have hab_card : (A ∆ B).ncard + 2 * (A ∩ B).ncard = A.ncard + B.ncard := by
    have hA_eq : A.ncard = (A \ B).ncard + (A ∩ B).ncard := by
      conv_lhs => rw [(sdiff_union_inter A B).symm]
      exact ncard_union_eq disjoint_sdiff_inter (hE.subset hAE).sdiff
        (hE.subset (inter_subset_left.trans hAE))
    have hB_eq : B.ncard = (B \ A).ncard + (A ∩ B).ncard := by
      conv_lhs => rw [(sdiff_union_inter B A).symm, inter_comm B A]
      exact ncard_union_eq (by rw [inter_comm]; exact disjoint_sdiff_inter) (hE.subset hBE).sdiff
        (hE.subset (inter_subset_left.trans hAE))
    have h3 := ncard_union_eq disjoint_sdiff_sdiff (hE.subset hAE).sdiff (hE.subset hBE).sdiff
    change (A ∆ B).ncard = _ at h3; omega
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← hunion_card, ← hab_card]; simp only [pow_add]; ring
private theorem ofReal_finsum_symAshkinTeller {E : Set β} [Finite E] (f : Set β → ℝ) (K K' : ℝ) :
    (∑ᶠ A ∈ 𝒫 E, ∑ᶠ B ∈ 𝒫 E, (f A : ℂ) * (f B : ℂ) *
        (Real.exp (-2 * K) : ℂ) ^ (A.ncard + B.ncard) * (Real.exp (-2 * K') : ℂ) ^ (A ∆ B).ncard) =
      ((∑ᶠ A ∈ 𝒫 E, ∑ᶠ B ∈ 𝒫 E, f A * f B * Real.exp (-2 * K * ((A.ncard : ℝ) + (B.ncard : ℝ)) -
          2 * K' * ((A ∆ B).ncard : ℝ)) : ℝ) : ℂ) := by
  classical
  have hP : (𝒫 E).Finite := (Set.toFinite E).powerset
  rw [finsum_mem_eq_finite_toFinset_sum _ hP, finsum_mem_eq_finite_toFinset_sum _ hP,
    Complex.ofReal_sum]; refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [finsum_mem_eq_finite_toFinset_sum _ hP, finsum_mem_eq_finite_toFinset_sum _ hP,
    Complex.ofReal_sum]; refine Finset.sum_congr rfl fun B _ ↦ ?_
  have hexp : Real.exp (-2 * K) ^ (A.ncard + B.ncard) * Real.exp (-2 * K') ^ (A ∆ B).ncard =
      Real.exp (-2 * K * ((A.ncard : ℝ) + (B.ncard : ℝ)) - 2 * K' * ((A ∆ B).ncard : ℝ)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul]
  exact congrArg Complex.ofReal (by rw [← hexp]; ring)
private theorem quad_param_identities {R : Type*} [Field R] [CharZero R] {a b w : R}
    (hw_ne : w ≠ 0) (hden : 2 - (1 + a * b) * w ≠ 0)
    (hq : (1 + a * b) * w ^ 2 - (3 + a ^ 2 + 2 * a * b) * w + 2 * (1 + a * b) = 0) :
    let lam := w - 1; let d := (1 - lam) / (1 + lam)
    let y := 4 * (1 + a * b - w) / (w * (2 - (1 + a * b) * w)); let α₀ := (1 + d) ^ 2 + y
    α₀ = 4 * (2 - w ^ 2) / (w ^ 2 * (2 - (1 + a * b) * w)) ∧
      lam * (1 + d) ^ 2 + y * d = a * b * α₀ ∧
      lam ^ 2 * (1 + d) ^ 2 + y * d ^ 2 = a ^ 2 * α₀ := by
  intro lam d y α₀
  have hd : d = (2 - w) / w := by dsimp [d, lam]; congr 1 <;> ring
  have h1d : 1 + d = 2 / w := by rw [hd, one_add_div hw_ne]; congr 1; ring
  have hwD := mul_ne_zero hw_ne hden
  have hw2D := mul_ne_zero (pow_ne_zero 2 hw_ne) hden
  have hw3D := mul_ne_zero (pow_ne_zero 3 hw_ne) hden
  have hα₀ : α₀ = 4 * (2 - w ^ 2) / (w ^ 2 * (2 - (1 + a * b) * w)) := by
    rw [eq_div_iff hw2D]; dsimp [α₀, y]
    rw [h1d, add_mul, div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hw_ne),
      show w ^ 2 * (2 - (1 + a * b) * w) = (w * (2 - (1 + a * b) * w)) * w by ring,
      ← mul_assoc, div_mul_cancel₀ _ hwD]; ring
  refine ⟨hα₀, mul_right_cancel₀ hw2D ?_, mul_right_cancel₀ hw3D ?_⟩
  · rw [hα₀, mul_assoc (a * b), div_mul_cancel₀ _ hw2D]; dsimp [y, lam]
    rw [h1d, hd, add_mul, div_pow, mul_assoc (w - 1), ← mul_assoc _ (w ^ 2),
      div_mul_cancel₀ _ (pow_ne_zero 2 hw_ne),
      show 4 * (1 + a * b - w) / (w * (2 - (1 + a * b) * w)) * ((2 - w) / w) *
          (w ^ 2 * (2 - (1 + a * b) * w)) =
        (4 * (1 + a * b - w) / (w * (2 - (1 + a * b) * w)) * (w * (2 - (1 + a * b) * w))) *
          ((2 - w) / w * w) by ring,
      div_mul_cancel₀ _ hwD, div_mul_cancel₀ _ hw_ne]; ring
  · rw [hα₀, show w ^ 3 * (2 - (1 + a * b) * w) = (w ^ 2 * (2 - (1 + a * b) * w)) * w by ring,
      mul_assoc (a ^ 2), ← mul_assoc (4 * (2 - w ^ 2) / _), div_mul_cancel₀ _ hw2D]; dsimp [y, lam]
    rw [h1d, hd, add_mul, div_pow, div_pow,
      show (w - 1) ^ 2 * (2 ^ 2 / w ^ 2) * (w ^ 2 * (2 - (1 + a * b) * w) * w) =
        (2 ^ 2 / w ^ 2 * w ^ 2) * ((w - 1) ^ 2 * (2 - (1 + a * b) * w) * w) by ring,
      div_mul_cancel₀ _ (pow_ne_zero 2 hw_ne),
      show 4 * (1 + a * b - w) / (w * (2 - (1 + a * b) * w)) * ((2 - w) ^ 2 / w ^ 2) *
          (w ^ 2 * (2 - (1 + a * b) * w) * w) =
        (4 * (1 + a * b - w) / (w * (2 - (1 + a * b) * w)) * (w * (2 - (1 + a * b) * w))) *
          ((2 - w) ^ 2 / w ^ 2 * w ^ 2) by ring,
      div_mul_cancel₀ _ hwD, div_mul_cancel₀ _ (pow_ne_zero 2 hw_ne)]
    linear_combination 4 * (2 - w ^ 2) * hq
/-- Normalized quadratic trace parameter
$(3 + e^{-4K} + 2 e^{-2K - 2K'}) / (1 + e^{-2K - 2K'})$ for the symmetric Ashkin–Teller model. -/
noncomputable def ashkinTellerQuadC (K K' : ℝ) : ℝ :=
  (3 + Real.exp (-2 * K) ^ 2 + 2 * Real.exp (-2 * K) * Real.exp (-2 * K')) /
    (1 + Real.exp (-2 * K) * Real.exp (-2 * K'))
/-- Unfolded definition of `ashkinTellerQuadC`. -/
theorem ashkinTellerQuadC_def (K K' : ℝ) :
    ashkinTellerQuadC K K' = (3 + Real.exp (-2 * K) ^ 2 + 2 * Real.exp (-2 * K) *
      Real.exp (-2 * K')) / (1 + Real.exp (-2 * K) * Real.exp (-2 * K')) := by rfl
/-- Explicit real $\lambda$-parameter for the symmetric Ashkin–Teller model when $0 < K' \le K$. -/
noncomputable def ashkinTellerRealLambda (K K' : ℝ) : ℝ :=
  (ashkinTellerQuadC K K' + Real.sqrt (ashkinTellerQuadC K K' ^ 2 - 8)) / 2 - 1
/-- Explicit real $y$-parameter for the symmetric Ashkin–Teller model when $0 < K' \le K$. -/
noncomputable def ashkinTellerRealY (K K' : ℝ) : ℝ :=
  let a := Real.exp (-2 * K); let b := Real.exp (-2 * K'); let w := 1 + ashkinTellerRealLambda K K'
  4 * (1 + a * b - w) / (w * (2 - (1 + a * b) * w))
/-- Explicit real edge-scale factor $\alpha_0 = (1 + \lambda^*)^2 + y$ when $0 < K' \le K$. -/
noncomputable def ashkinTellerRealScale (K K' : ℝ) : ℝ :=
  (1 + Graph.realDualLambda (ashkinTellerRealLambda K K')) ^ 2 + ashkinTellerRealY K K'
private theorem ashkinTellerReal_params_valid {K K' : ℝ} (hK' : 0 < K') (hKK' : K' ≤ K) :
    let lam := ashkinTellerRealLambda K K'; let y := ashkinTellerRealY K K'
    let α₀ := ashkinTellerRealScale K K'
    0 ≤ lam ∧ lam ≤ 1 ∧ 0 < y ∧ 0 < α₀ ∧
      lam * (1 + Graph.realDualLambda lam) ^ 2 + y * Graph.realDualLambda lam =
        Real.exp (-2 * K) * Real.exp (-2 * K') * α₀ ∧
      lam ^ 2 * (1 + Graph.realDualLambda lam) ^ 2 + y * (Graph.realDualLambda lam) ^ 2 =
        Real.exp (-2 * K) ^ 2 * α₀ := by
  set a := Real.exp (-2 * K); set b := Real.exp (-2 * K'); set c := ashkinTellerQuadC K K'
  have ha0 : 0 < a := Real.exp_pos _; have hb1 : b < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hab_le : a ≤ b := Real.exp_le_exp.mpr (by linarith)
  have h1ab : 0 < 1 + a * b := by have := Real.exp_pos (-2 * K'); positivity
  have hcd : (1 + a * b) * c = 3 + a ^ 2 + 2 * a * b := by
    dsimp [c, ashkinTellerQuadC, a, b]; field_simp
  have hc_gt : 2 * Real.sqrt 2 < c := by
    have hdiff : c - ((1 + a) + 2 / (1 + a)) =
        a * (1 + a ^ 2) * (1 - b) / ((1 + a * b) * (1 + a)) := by
      dsimp [c, ashkinTellerQuadC, a, b]; field_simp; ring
    have hpos_diff : 0 < c - ((1 + a) + 2 / (1 + a)) := by
      rw [hdiff]
      exact div_pos (mul_pos (mul_pos ha0 (by positivity)) (by linarith)) (by positivity)
    have hamgm : 0 ≤ ((1 + a) + 2 / (1 + a)) - 2 * Real.sqrt 2 := by
      rw [show ((1 + a) + 2 / (1 + a)) - 2 * Real.sqrt 2 = (1 + a - Real.sqrt 2) ^ 2 / (1 + a) by
        field_simp; linear_combination -(Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))]
      exact div_nonneg (sq_nonneg _) (by positivity)
    linarith
  have hdisc_pos : 0 < c ^ 2 - 8 := by
    have h8 : (2 * Real.sqrt 2) ^ 2 = 8 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  set s := Real.sqrt (c ^ 2 - 8)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc_pos; have hs_sq := Real.sq_sqrt hdisc_pos.le
  set w := (c + s) / 2
  have hcw : w ^ 2 - c * w + 2 = 0 := by dsimp [w]; linear_combination hs_sq / 4
  have hq : (1 + a * b) * w ^ 2 - (3 + a ^ 2 + 2 * a * b) * w + 2 * (1 + a * b) = 0 := by
    linear_combination (1 + a * b) * hcw + w * hcd
  have hw_gt_one : 1 < w := by
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp [w]; linarith
  have hc_le_three : c ≤ 3 := by
    have h3 : (1 + a * b) * (3 - c) = a * (b - a) := by linear_combination -hcd
    have hnn : 0 ≤ (1 + a * b) * (3 - c) := h3 ▸ mul_nonneg ha0.le (by linarith)
    nlinarith
  have hw_le_two : w ≤ 2 := by
    have : s ^ 2 ≤ (4 - c) ^ 2 := by rw [hs_sq]; linarith
    have : s ≤ 4 - c := by nlinarith
    dsimp [w]; linarith
  have hb2 : b ^ 2 - 1 < 0 := by have := Real.exp_pos (-2 * K'); nlinarith
  have hroot_gt : ∀ u : ℝ, u ^ 2 - c * u + 2 < 0 → u < w := fun u hu_neg ↦ by
    have hfac : u ^ 2 - c * u + 2 = (u - (c - s) / 2) * (u - w) := by
      dsimp [w]; linear_combination hs_sq / 4
    by_contra hle; have : (c - s) / 2 < w := by dsimp [w]; linarith
    exact not_le_of_gt hu_neg (hfac ▸ mul_nonneg (by linarith) (by linarith))
  have h1ab_lt_w : 1 + a * b < w := hroot_gt (1 + a * b) (by
    rw [show (1 + a * b) ^ 2 - c * (1 + a * b) + 2 = (1 + a * b) ^ 2 + 2 - (1 + a * b) * c by ring,
      hcd, show (1 + a * b) ^ 2 + 2 - (3 + a ^ 2 + 2 * a * b) = a ^ 2 * (b ^ 2 - 1) by ring]
    exact mul_neg_of_pos_of_neg (by positivity) hb2)
  have h2_lt_abw : 2 < (1 + a * b) * w := by
    rw [mul_comm]; refine (div_lt_iff₀ h1ab).mp (hroot_gt (2 / (1 + a * b)) ?_)
    have hid : (2 / (1 + a * b)) ^ 2 - c * (2 / (1 + a * b)) + 2 =
        2 * a ^ 2 * (b ^ 2 - 1) / (1 + a * b) ^ 2 := by
      rw [div_pow, show c * (2 / (1 + a * b)) = 2 * ((1 + a * b) * c) / (1 + a * b) ^ 2 by
        field_simp [h1ab.ne'], hcd]; field_simp [h1ab.ne']; ring
    rw [hid]; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hb2)
      (sq_pos_of_pos h1ab)
  have hlam_eq : ashkinTellerRealLambda K K' = w - 1 := rfl
  have hy_eq : ashkinTellerRealY K K' = 4 * (1 + a * b - w) / (w * (2 - (1 + a * b) * w)) := by
    dsimp [ashkinTellerRealY]; rw [hlam_eq, add_sub_cancel]
  have hy_pos : 0 < ashkinTellerRealY K K' := by
    rw [hy_eq]
    exact div_pos_of_neg_of_neg (by linarith) (mul_neg_of_pos_of_neg (by linarith) (by linarith))
  obtain ⟨-, h1, h2⟩ := quad_param_identities (by linarith) (by linarith) hq
  refine ⟨by rw [hlam_eq]; linarith, by rw [hlam_eq]; linarith, hy_pos,
    by dsimp [ashkinTellerRealScale]; positivity, ?_, ?_⟩
  · simpa [ashkinTellerRealScale, Graph.realDualLambda_def, hlam_eq, hy_eq] using h1
  · simpa [ashkinTellerRealScale, Graph.realDualLambda_def, hlam_eq, hy_eq] using h2
/-- Real binary-function $\lambda$-Tutte–Whitney identity: for `0 < K' ≤ K` and nonnegative
`f : Set β → ℝ` with `0 < f ∅`, `binarySymAshkinTeller` is obtained from
`Graph.realLambdaTutteWhitney E f`. -/
theorem binarySymAshkinTeller_eq_realLambdaTutteWhitney {E : Set β} [Finite E]
    (f : Set β → ℝ) {K K' : ℝ} (hK' : 0 < K') (hKK' : K' ≤ K)
    (hf0 : 0 < f ∅) (hf : ∀ W ⊆ E, 0 ≤ f W) :
    let lam := ashkinTellerRealLambda K K'; let y := ashkinTellerRealY K K'
    let x := 4 / y; let α₀ := ashkinTellerRealScale K K'
    0 ≤ lam ∧ lam ≤ 1 ∧ 0 < x ∧ 0 < y ∧ 0 < α₀ ∧
      (∀ e ∈ E, f ∅ + lam * f {e} ≠ 0 ∧ f ∅ + Graph.realDualLambda lam * f {e} ≠ 0) ∧
      (∀ X ⊆ E, 0 < Graph.realLambdaPartSum E f lam X) ∧
      binarySymAshkinTeller E f K K' = Real.exp ((2 * K + K') * (E.ncard : ℝ)) * α₀⁻¹ ^ E.ncard *
        (Graph.realLambdaPartSum E f lam E) ^ 2 * y ^ Graph.realLambdaRank E f lam E *
        Graph.realLambdaTutteWhitney E f lam x y := by
  classical
  obtain ⟨hlam0, hlam1, hy, hα₀, hrel1, hrel2⟩ := ashkinTellerReal_params_valid hK' hKK'
  set lam := ashkinTellerRealLambda K K'; set y := ashkinTellerRealY K K'
  set α₀ := ashkinTellerRealScale K K'
  have hd0 : 0 ≤ Graph.realDualLambda lam := by
    rw [Graph.realDualLambda_def]; exact div_nonneg (by linarith) (by linarith)
  have hden : ∀ e ∈ E, f ∅ + lam * f {e} ≠ 0 ∧ f ∅ + Graph.realDualLambda lam * f {e} ≠ 0 :=
    fun e he ↦ ⟨(add_pos_of_pos_of_nonneg hf0 (mul_nonneg hlam0
        (hf {e} (singleton_subset_iff.mpr he)))).ne',
      (add_pos_of_pos_of_nonneg hf0 (mul_nonneg hd0
        (hf {e} (singleton_subset_iff.mpr he)))).ne'⟩
  have hpos : ∀ X ⊆ E, 0 < Graph.realLambdaPartSum E f lam X := fun X _ ↦ by
    have hfinP : (𝒫 E).Finite := (Set.toFinite E).powerset
    rw [Graph.realLambdaPartSum_def, finsum_mem_eq_finite_toFinset_sum _ hfinP]
    exact lt_of_lt_of_le (by simpa using hf0)
      (Finset.single_le_sum (fun W hW ↦ mul_nonneg (mul_nonneg (pow_nonneg hlam0 _)
        (pow_nonneg hd0 _)) (hf W (hfinP.mem_toFinset.mp hW)))
        (hfinP.mem_toFinset.mpr (empty_subset E)))
  refine ⟨hlam0, hlam1, div_pos (by norm_num) hy, hy, hα₀, hden, hpos, ?_⟩
  have hZE_C : Graph.lambdaPartSum E (fun W ↦ (f W : ℂ)) (lam : ℂ) E ≠ 0 := by
    rw [← Graph.ofReal_realLambdaPartSum]; exact Complex.ofReal_ne_zero.mpr (hpos E Subset.rfl).ne'
  have hyp := Graph.realLambdaTutteWhitney_hyperbola_eq f 2 (by linarith : -1 < lam) hy hpos
  rw [show ((2 : ℝ) ^ (2 : ℕ) / y) = 4 / y by norm_num] at hyp
  have hmainC := hyperbola_two_mul_partSum_sq (E := E) (fun W ↦ (f W : ℂ)) (lam : ℂ) (y : ℂ)
    (α₀ : ℂ) (Real.exp (-2 * K) : ℂ) (Real.exp (-2 * K') : ℂ) hZE_C
    (by dsimp [α₀, ashkinTellerRealScale, lam, y]; simp [Graph.ofReal_realDualLambda])
    (by have := congrArg Complex.ofReal hrel1; simpa [Graph.ofReal_realDualLambda] using this)
    (by have := congrArg Complex.ofReal hrel2; simpa [Graph.ofReal_realDualLambda] using this)
  rw [← hyp, ← Graph.ofReal_realLambdaPartSum, ofReal_finsum_symAshkinTeller] at hmainC
  have hmainR : Graph.realLambdaPartSum E f lam E ^ 2 *
      (y ^ Graph.realLambdaRank E f lam E * Graph.realLambdaTutteWhitney E f lam (4 / y) y) =
      α₀ ^ E.ncard * ∑ᶠ A ∈ 𝒫 E, ∑ᶠ B ∈ 𝒫 E, f A * f B *
        Real.exp (-2 * K * ((A.ncard : ℝ) + (B.ncard : ℝ)) - 2 * K' * ((A ∆ B).ncard : ℝ)) :=
    Complex.ofReal_injective (by simpa using hmainC)
  have hS : (∑ᶠ A ∈ 𝒫 E, ∑ᶠ B ∈ 𝒫 E, f A * f B *
      Real.exp (-2 * K * ((A.ncard : ℝ) + (B.ncard : ℝ)) - 2 * K' * ((A ∆ B).ncard : ℝ))) =
      α₀⁻¹ ^ E.ncard * (Graph.realLambdaPartSum E f lam E ^ 2 *
        (y ^ Graph.realLambdaRank E f lam E * Graph.realLambdaTutteWhitney E f lam (4 / y) y)) := by
    rw [hmainR, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hα₀.ne', one_pow, one_mul]
  rw [binarySymAshkinTeller_def, hS]; ring
/-- Real-regime $\lambda$-Tutte–Whitney identity on finite multigraphs: for `0 < K' ≤ K` and
finite `G`, expresses `symAshkinTellerPartition` via `Graph.realLambdaTutteWhitney`. -/
theorem symAshkinTellerPartition_eq_realLambdaTutteWhitney (G : _root_.Graph α β)
    [Finite V(G)] [Finite E(G)] {K K' : ℝ} (hK' : 0 < K') (hKK' : K' ≤ K) :
    let lam := ashkinTellerRealLambda K K'; let y := ashkinTellerRealY K K'
    let x := 4 / y; let α₀ := ashkinTellerRealScale K K'; let f := Graph.graphicRealBinaryFun G
    0 ≤ lam ∧ lam ≤ 1 ∧ 0 < x ∧ 0 < y ∧
      (∀ e ∈ E(G), f ∅ + lam * f {e} ≠ 0 ∧ f ∅ + Graph.realDualLambda lam * f {e} ≠ 0) ∧
      (∀ X ⊆ E(G), 0 < Graph.realLambdaPartSum E(G) f lam X) ∧
      symAshkinTellerPartition G K K' =
        (4 : ℝ) ^ G.componentCount * Real.exp ((2 * K + K') * (E(G).ncard : ℝ)) *
          α₀⁻¹ ^ E(G).ncard * (Graph.realLambdaPartSum E(G) f lam E(G)) ^ 2 *
          y ^ Graph.realLambdaRank E(G) f lam E(G) *
          Graph.realLambdaTutteWhitney E(G) f lam x y := by
  have hf0 : 0 < Graph.graphicRealBinaryFun G ∅ := by
    rw [Graph.graphicRealBinaryFun_empty]; norm_num
  have hf : ∀ W ⊆ E(G), 0 ≤ Graph.graphicRealBinaryFun G W := fun W _ ↦ by
    rw [Graph.graphicRealBinaryFun_def]; split_ifs <;> norm_num
  obtain ⟨h0, h1, hx, hy, -, hden, hpos, hbin⟩ :=
    binarySymAshkinTeller_eq_realLambdaTutteWhitney (E := E(G)) (Graph.graphicRealBinaryFun G)
      hK' hKK' hf0 hf
  refine ⟨h0, h1, hx, hy, hden, hpos, ?_⟩
  rw [symAshkinTellerPartition_eq_four_pow_mul_binarySymAshkinTeller, hbin]; ring
/-- Binary-function $\lambda$-deletion–contraction recurrence at `e ∈ E` (lines 1439–1441). -/
theorem binarySymAshkinTeller_eq_add_realLambdaReduce {E : Set β} [Finite E]
    (f : Set β → ℝ) {K K' : ℝ} {e : β} (he : e ∈ E) (hK' : 0 < K') (hKK' : K' ≤ K)
    (hf0 : 0 < f ∅) (hf : ∀ W ⊆ E, 0 ≤ f W) :
    let lam := ashkinTellerRealLambda K K'; let y := ashkinTellerRealY K K'; let x := 4 / y
    Graph.realLambdaTutteWhitney E f lam x y =
      x ^ Graph.realColoopiness E f lam e *
          Graph.realLambdaTutteWhitney (E \ {e}) (Graph.realLambdaReduce f lam e) lam x y +
        y ^ Graph.realLoopiness E f lam e * Graph.realLambdaTutteWhitney (E \ {e})
          (Graph.realLambdaReduce f (Graph.realDualLambda lam) e) lam x y := by
  obtain ⟨h0, h1, hx, hy, -, -, -, -⟩ :=
    binarySymAshkinTeller_eq_realLambdaTutteWhitney f hK' hKK' hf0 hf
  exact Graph.realLambdaTutteWhitney_eq_add_of_nonneg f he h0 h1 hf0 hf hx hy
/-- Explicit complex $\lambda$-parameter for `symAshkinTellerPartition` across $\mathbb{R}^2$. -/
noncomputable def ashkinTellerComplexLambda (K K' : ℝ) : ℂ :=
  if K' = 0 then (Real.exp (-2 * K) : ℂ) else ((ashkinTellerQuadC K K' : ℂ) +
    Complex.cpow ((ashkinTellerQuadC K K' : ℂ) ^ 2 - 8) (1 / 2 : ℂ)) / 2 - 1
/-- Explicit complex $y$-parameter for `symAshkinTellerPartition` across $\mathbb{R}^2$. -/
noncomputable def ashkinTellerComplexY (K K' : ℝ) : ℂ :=
  if K' = 0 then 0 else
    let a : ℂ := Real.exp (-2 * K); let b : ℂ := Real.exp (-2 * K')
    let w : ℂ := 1 + ashkinTellerComplexLambda K K'
    4 * (1 + a * b - w) / (w * (2 - (1 + a * b) * w))
/-- Explicit complex edge-scale factor $\alpha_0 = (1 + \lambda^*)^2 + y$ across $\mathbb{R}^2$. -/
noncomputable def ashkinTellerComplexScale (K K' : ℝ) : ℂ :=
  (1 + Graph.dualLambda (ashkinTellerComplexLambda K K')) ^ 2 + ashkinTellerComplexY K K'
/-- General complex hyperbola $\lambda$-Tutte–Whitney identity: away from the self-dual locus
(`K' = 0` or `ashkinTellerQuadC K K' ≠ 2 * Real.sqrt 2`), `(symAshkinTellerPartition G K K' : ℂ)`
is given by `Graph.hyperbolaLambdaTutteWhitney`. -/
theorem symAshkinTellerPartition_eq_hyperbolaLambdaTutteWhitney (G : _root_.Graph α β)
    [Finite V(G)] [Finite E(G)] {K K' : ℝ}
    (hc : K' = 0 ∨ ashkinTellerQuadC K K' ≠ 2 * Real.sqrt 2)
    (hZE : Graph.lambdaPartSum E(G) (Graph.graphicBinaryFun G)
      (ashkinTellerComplexLambda K K') E(G) ≠ 0) :
    let lam := ashkinTellerComplexLambda K K'; let y := ashkinTellerComplexY K K'
    let α₀ := ashkinTellerComplexScale K K'
    α₀ ≠ 0 ∧ (symAshkinTellerPartition G K K' : ℂ) =
      (4 : ℂ) ^ G.componentCount * (Real.exp ((2 * K + K') * (E(G).ncard : ℝ)) : ℂ) *
        α₀⁻¹ ^ E(G).ncard *
        (Graph.lambdaPartSum E(G) (Graph.graphicBinaryFun G) lam E(G)) ^ 2 *
        Graph.hyperbolaLambdaTutteWhitney E(G) (Graph.graphicBinaryFun G) lam 2 y := by
  set aR := Real.exp (-2 * K); set bR := Real.exp (-2 * K')
  set a : ℂ := (aR : ℂ); set b : ℂ := (bR : ℂ)
  have hparams : ashkinTellerComplexScale K K' ≠ 0 ∧
      ashkinTellerComplexLambda K K' *
          (1 + Graph.dualLambda (ashkinTellerComplexLambda K K')) ^ 2 +
        ashkinTellerComplexY K K' * Graph.dualLambda (ashkinTellerComplexLambda K K') =
        a * b * ashkinTellerComplexScale K K' ∧
      ashkinTellerComplexLambda K K' ^ 2 *
          (1 + Graph.dualLambda (ashkinTellerComplexLambda K K')) ^ 2 +
        ashkinTellerComplexY K K' * Graph.dualLambda (ashkinTellerComplexLambda K K') ^ 2 =
        a ^ 2 * ashkinTellerComplexScale K K' := by
    by_cases hK'0 : K' = 0
    · have hb1 : b = 1 := by dsimp [b, bR]; rw [hK'0]; simp
      have hlam_eq : ashkinTellerComplexLambda K K' = a := by
        simp [ashkinTellerComplexLambda, hK'0, a, aR]
      have hy_eq : ashkinTellerComplexY K K' = 0 := by simp [ashkinTellerComplexY, hK'0]
      have h1a_ne : (1 : ℂ) + a ≠ 0 := by
        simpa [a] using Complex.ofReal_ne_zero.mpr (by positivity : 0 < 1 + aR).ne'
      have h1d : 1 + Graph.dualLambda a = 2 / (1 + a) := by
        rw [Graph.dualLambda_def]; field_simp [h1a_ne]; ring
      have hα₀_eq : ashkinTellerComplexScale K K' = (2 / (1 + a)) ^ 2 := by
        dsimp [ashkinTellerComplexScale]; rw [hlam_eq, h1d, hy_eq, add_zero]
      exact ⟨hα₀_eq ▸ pow_ne_zero 2 (div_ne_zero (by norm_num) h1a_ne),
        by rw [hα₀_eq, hlam_eq, hy_eq, h1d, hb1]; ring, by rw [hα₀_eq, hlam_eq, hy_eq, h1d]; ring⟩
    · have hc_ne := hc.resolve_left hK'0
      set cR := ashkinTellerQuadC K K'; set c : ℂ := (cR : ℂ)
      set s : ℂ := Complex.cpow (c ^ 2 - 8) (1 / 2 : ℂ)
      have hs_sq : s ^ 2 = c ^ 2 - 8 := by
        dsimp [s]; rw [← Complex.cpow_natCast, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by
          push_cast; norm_num, ← Complex.cpow_mul]
        · norm_num
        · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero]
          linarith [Complex.neg_pi_lt_log_im (c ^ 2 - 8), Real.pi_pos]
        · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero]
          linarith [Complex.log_im_le_pi (c ^ 2 - 8), Real.pi_pos]
      set w : ℂ := (c + s) / 2
      have hlam_eq : ashkinTellerComplexLambda K K' = w - 1 := by
        dsimp [ashkinTellerComplexLambda, w, c, s]; rw [ite_eq_right_iff.mpr fun h ↦ (hK'0 h).elim]
      have h1ab : (1 : ℂ) + a * b ≠ 0 := by
        simpa [a, b] using Complex.ofReal_ne_zero.mpr (by positivity : 0 < 1 + aR * bR).ne'
      have hcw : w ^ 2 - c * w + 2 = 0 := by dsimp [w]; linear_combination hs_sq / 4
      have hcd : (1 + a * b) * c = 3 + a ^ 2 + 2 * a * b := by
        have hR : (1 + aR * bR) * cR = 3 + aR ^ 2 + 2 * aR * bR := by
          dsimp [cR, ashkinTellerQuadC, aR, bR]; field_simp
        have hC := congrArg Complex.ofReal hR; push_cast at hC; exact hC
      have hq : (1 + a * b) * w ^ 2 - (3 + a ^ 2 + 2 * a * b) * w + 2 * (1 + a * b) = 0 := by
        linear_combination (1 + a * b) * hcw + w * hcd
      have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0] at hcw; norm_num at hcw
      have hden_ne : 2 - (1 + a * b) * w ≠ 0 := fun h0 ↦ by
        have hw_div : w = 2 / (1 + a * b) := by
          rw [eq_div_iff h1ab, mul_comm]; exact (sub_eq_zero.mp h0).symm
        rw [hw_div, show (1 + a * b) * (2 / (1 + a * b)) ^ 2 - (3 + a ^ 2 + 2 * a * b) *
            (2 / (1 + a * b)) + 2 * (1 + a * b) = 2 * a ^ 2 * (b ^ 2 - 1) / (1 + a * b) by
            field_simp [h1ab]; ring, div_eq_zero_iff] at hq
        have ha_ne : a ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos (-2 * K)).ne'
        have hb2_ne : b ^ 2 - 1 ≠ 0 := fun hsq ↦ by
          have hsqR : bR ^ 2 - 1 = 0 := Complex.ofReal_injective (by push_cast; exact hsq)
          have hb1_eq : bR = 1 := by have : 0 < bR := Real.exp_pos _; nlinarith
          have hlog := congrArg Real.log hb1_eq
          dsimp [bR] at hlog; rw [Real.log_exp, Real.log_one] at hlog; exact hK'0 (by linarith)
        exact hq.elim (fun hm ↦ hb2_ne ((mul_eq_zero.mp hm).resolve_left
          (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha_ne)))) h1ab
      have hw2_ne : 2 - w ^ 2 ≠ 0 := fun h0 ↦ by
        have hw2 : w ^ 2 = 2 := (sub_eq_zero.mp h0).symm
        have hcw4 : c * w = 4 := by linear_combination -hcw + hw2
        have hc2_8 : c ^ 2 = 8 := by linear_combination ((c * w + 4) / 2) * hcw4 - (c ^ 2 / 2) * hw2
        have hcR2 : cR ^ 2 = 8 := Complex.ofReal_injective (by push_cast; exact hc2_8)
        have : 0 < cR := by dsimp [cR, ashkinTellerQuadC]; positivity
        have : (2 * Real.sqrt 2) ^ 2 = 8 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        exact hc_ne (by nlinarith [Real.sqrt_nonneg 2])
      have hy_eq :
          ashkinTellerComplexY K K' = 4 * (1 + a * b - w) / (w * (2 - (1 + a * b) * w)) := by
        dsimp [ashkinTellerComplexY]
        rw [ite_eq_right_iff.mpr fun h ↦ (hK'0 h).elim, hlam_eq, add_sub_cancel]
      obtain ⟨h0, h1, h2⟩ := quad_param_identities hw_ne hden_ne hq
      have hsc :
          ashkinTellerComplexScale K K' = 4 * (2 - w ^ 2) / (w ^ 2 * (2 - (1 + a * b) * w)) := by
        simpa [ashkinTellerComplexScale, Graph.dualLambda_def, hlam_eq, hy_eq] using h0
      exact ⟨hsc ▸ div_ne_zero (mul_ne_zero (by norm_num) hw2_ne)
          (mul_ne_zero (pow_ne_zero 2 hw_ne) hden_ne),
        by simpa [ashkinTellerComplexScale, Graph.dualLambda_def, hlam_eq, hy_eq] using h1,
        by simpa [ashkinTellerComplexScale, Graph.dualLambda_def, hlam_eq, hy_eq] using h2⟩
  obtain ⟨hα₀_ne, h1, h2⟩ := hparams; refine ⟨hα₀_ne, ?_⟩
  have hmain := hyperbola_two_mul_partSum_sq (E := E(G)) (Graph.graphicBinaryFun G)
    (ashkinTellerComplexLambda K K') (ashkinTellerComplexY K K') (ashkinTellerComplexScale K K')
    a b hZE rfl h1 h2
  have hgfun : Graph.graphicBinaryFun G = fun W ↦ (Graph.graphicRealBinaryFun G W : ℂ) :=
    funext fun W ↦ (Graph.ofReal_graphicRealBinaryFun G W).symm
  rw [hgfun, ofReal_finsum_symAshkinTeller, ← hgfun] at hmain
  have hS : (((∑ᶠ A ∈ 𝒫 E(G), ∑ᶠ B ∈ 𝒫 E(G),
      Graph.graphicRealBinaryFun G A * Graph.graphicRealBinaryFun G B *
      Real.exp (-2 * K * ((A.ncard : ℝ) + (B.ncard : ℝ)) -
        2 * K' * ((A ∆ B).ncard : ℝ)) : ℝ) : ℂ)) =
      (ashkinTellerComplexScale K K')⁻¹ ^ E(G).ncard *
        (Graph.lambdaPartSum E(G) (Graph.graphicBinaryFun G)
            (ashkinTellerComplexLambda K K') E(G) ^ 2 *
          Graph.hyperbolaLambdaTutteWhitney E(G) (Graph.graphicBinaryFun G)
            (ashkinTellerComplexLambda K K') 2 (ashkinTellerComplexY K K')) := by
    rw [hmain, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hα₀_ne, one_pow, one_mul]
  rw [symAshkinTellerPartition_eq_four_pow_mul_binarySymAshkinTeller, binarySymAshkinTeller_def]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]; rw [hS]; ring
/-- At the self-dual point $\lambda = \sqrt{2} - 1$ ($\lambda^* = \lambda$), every binary function
`f` with positive partition sum has `(Q^(λ) f)(X) = |X| / 2`, independent of `f`. -/
theorem realLambdaRank_selfDual_eq {E : Set β} [Finite E] (f : Set β → ℝ)
    (hZ0 : 0 < Graph.realLambdaPartSum E f (Real.sqrt 2 - 1) ∅) {X : Set β} :
    Graph.realLambdaRank E f (Real.sqrt 2 - 1) X = (X.ncard : ℝ) / 2 := by
  let lam := Real.sqrt 2 - 1
  have hsd : Graph.realDualLambda lam = lam := by
    rw [Graph.realDualLambda_def]; dsimp [lam]
    have hne : (1 : ℝ) + (Real.sqrt 2 - 1) ≠ 0 := by
      rw [add_sub_cancel]; exact (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]; linear_combination -Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hZeq : Graph.realLambdaPartSum E f lam X = Graph.realLambdaPartSum E f lam ∅ := by
    rw [Graph.realLambdaPartSum_def, Graph.realLambdaPartSum_def, hsd]
    refine finsum_mem_congr rfl fun W hW ↦ ?_
    have hWfin : W.Finite := (Set.toFinite E).subset hW
    have hw : (W \ X).ncard + (W ∩ X).ncard = W.ncard := by
      rw [← ncard_union_eq disjoint_sdiff_inter hWfin.sdiff (hWfin.subset inter_subset_left),
        sdiff_union_inter]
    rw [sdiff_empty, inter_empty, ncard_empty, pow_zero, mul_one, ← pow_add, hw]
  rw [Graph.realLambdaRank_def, hZeq, mul_div_cancel_right₀ _ hZ0.ne', hsd,
    show 1 + lam = Real.sqrt 2 by dsimp [lam]; ring, Real.logb_pow, Real.sqrt_eq_rpow,
    Real.logb_rpow (by norm_num) (by norm_num)]; ring

end LambdaTutteWhitneyReduction
end Papers.arxiv_2406_15746
end
