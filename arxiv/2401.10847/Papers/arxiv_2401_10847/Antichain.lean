module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asier Calbet, Andrea Freschi, "The
   Asymptotic Behaviour of $sat(n,\mathcal{F})$", arXiv:2401.10847,
   https://arxiv.org/abs/2401.10847, DOI: https://doi.org/10.37236/13055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Dense Antichains of Finite Simple Graphs

This module establishes the existence of an antichain of finite simple graphs (under subgraph
containment `⊑`) whose `m`-edge slice has super-exponential size
$\exp(m \log m + O(m \log \log m))$ while every graph in the `m`-edge slice has
$\lfloor m / \log m \rfloor$ vertices and minimum degree $\Omega(\log m)$, proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2401_10847.IsGraphAntichain`: predicate asserting that a set of finite labeled
  graphs `Σ n : ℕ, SimpleGraph (Fin n)` is an antichain under subgraph containment `⊑`.
- `Papers.arxiv_2401_10847.edgeSlice`: the subset of graphs in a family having `m` edges.
- `Papers.arxiv_2401_10847.choose_choose_two_mul_le_exp`: elementary upper bound
  $\binom{\binom{2m}{2}}{m} \le \exp(m \log m + \log(2e) m)$ for $m \ge 1$.
- `Papers.arxiv_2401_10847.exists_dense_antichain`: quantitative version of the dense antichain
  construction with exact floor cardinalities and vertex counts above threshold `M`.
- `Papers.arxiv_2401_10847.exists_antichain_asymptotic`: asymptotic formulation of the dense
  graph antichain existence theorem.

## Source correspondence

- `main.tex`, lines 273–334 (`\label{antichain}`,
  `arXiv:2401.10847`): `Papers.arxiv_2401_10847.IsGraphAntichain`,
  `Papers.arxiv_2401_10847.edgeSlice`, `Papers.arxiv_2401_10847.exists_dense_antichain`, and
  `Papers.arxiv_2401_10847.exists_antichain_asymptotic`.
- `main.tex`, line 366 (`arXiv:2401.10847`):
  `Papers.arxiv_2401_10847.choose_choose_two_mul_le_exp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_10847

open SimpleGraph

/-- Classical decidability of adjacency on `SimpleGraph (Fin n)` for `SimpleGraph.minDegree`. -/
noncomputable scoped instance instDecidableRelFinAdj {n : ℕ} (G : SimpleGraph (Fin n)) :
    DecidableRel G.Adj :=
  Classical.decRel G.Adj

/-! ### Antichains and edge slices -/

/-- A family `𝒜` of finite graphs on `Fin n` is an antichain under subgraph containment `⊑` if no
two distinct members satisfy `G.2 ⊑ H.2`. -/
def IsGraphAntichain (𝒜 : Set (Σ n : ℕ, SimpleGraph (Fin n))) : Prop :=
  ∀ G ∈ 𝒜, ∀ H ∈ 𝒜, G ≠ H → ¬ (G.2 ⊑ H.2)

/-- Definitional unfolding of `IsGraphAntichain`. -/
theorem isGraphAntichain_def (𝒜 : Set (Σ n : ℕ, SimpleGraph (Fin n))) :
    IsGraphAntichain 𝒜 = (∀ G ∈ 𝒜, ∀ H ∈ 𝒜, G ≠ H → ¬ (G.2 ⊑ H.2)) :=
  rfl

/-- Logical characterization of `IsGraphAntichain`. -/
@[simp, grind =]
theorem isGraphAntichain_iff {𝒜 : Set (Σ n : ℕ, SimpleGraph (Fin n))} :
    IsGraphAntichain 𝒜 ↔ ∀ G ∈ 𝒜, ∀ H ∈ 𝒜, G ≠ H → ¬ (G.2 ⊑ H.2) :=
  Iff.rfl

/-- Distinct graphs in a graph antichain cannot be isomorphic. -/
theorem IsGraphAntichain.not_iso {𝒜 : Set (Σ n : ℕ, SimpleGraph (Fin n))}
    (h𝒜 : IsGraphAntichain 𝒜) {G H : Σ n : ℕ, SimpleGraph (Fin n)}
    (hG : G ∈ 𝒜) (hH : H ∈ 𝒜) (hne : G ≠ H) :
    IsEmpty (G.2 ≃g H.2) :=
  ⟨fun e ↦ h𝒜 G hG H hH hne e.isContained⟩

/-- The `m`-edge slice of a family `𝒜` of finite graphs, consisting of all `G ∈ 𝒜` with exactly
`m` edges. -/
def edgeSlice (𝒜 : Set (Σ n : ℕ, SimpleGraph (Fin n))) (m : ℕ) :
    Set (Σ n : ℕ, SimpleGraph (Fin n)) :=
  {G ∈ 𝒜 | G.2.edgeSet.ncard = m}

/-- Definitional unfolding of `edgeSlice`. -/
theorem edgeSlice_def (𝒜 : Set (Σ n : ℕ, SimpleGraph (Fin n))) (m : ℕ) :
    edgeSlice 𝒜 m = {G ∈ 𝒜 | G.2.edgeSet.ncard = m} :=
  rfl

/-- Membership characterization for `edgeSlice`. -/
@[simp, grind =]
theorem mem_edgeSlice_iff {𝒜 : Set (Σ n : ℕ, SimpleGraph (Fin n))} {m : ℕ}
    {G : Σ n : ℕ, SimpleGraph (Fin n)} :
    G ∈ edgeSlice 𝒜 m ↔ G ∈ 𝒜 ∧ G.2.edgeSet.ncard = m :=
  Iff.rfl

/-! ### Elementary binomial coefficient inequalities -/

private lemma descFactorial_cast_eq_prod (a b : ℕ) :
    ((a.descFactorial b : ℕ) : ℝ) = ∏ i ∈ Finset.range b, ((a : ℝ) - i) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.prod_range_succ, ← ih]
    rcases le_or_gt b a with hba | hab
    · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hba, mul_comm]
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hab]

private lemma choose_mul_factorial_eq_desc (a b : ℕ) :
    (a.choose b : ℝ) * b.factorial = ((a.descFactorial b : ℕ) : ℝ) := by
  have h : a.choose b * b.factorial = a.descFactorial b := by
    rw [mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose a b).symm
  exact_mod_cast h

private lemma choose_le_exp_mul_div_pow {a b : ℕ} (hb : 1 ≤ b) :
    (a.choose b : ℝ) ≤ (Real.exp 1 * a / b) ^ b := by
  have hb_pos : (0 : ℝ) < b := by positivity
  calc
    (a.choose b : ℝ) ≤ (a ^ b : ℝ) / (b.factorial : ℝ) := Nat.choose_le_pow_div b a
    _ = ((b : ℝ) ^ b / (b.factorial : ℝ)) * ((a : ℝ) / b) ^ b := by
      rw [div_pow, div_mul_div_comm, mul_comm ((b : ℝ) ^ b),
        mul_div_mul_right _ _ (pow_ne_zero b hb_pos.ne')]
    _ ≤ Real.exp b * ((a : ℝ) / b) ^ b := by
      gcongr; exact Real.pow_div_factorial_le_exp (b : ℝ) hb_pos.le b
    _ = (Real.exp 1 ^ b) * ((a : ℝ) / b) ^ b := by rw [← Real.exp_nat_mul, mul_one]
    _ = (Real.exp 1 * a / b) ^ b := by rw [← mul_pow, mul_div_assoc]

private lemma div_pow_le_choose {a b : ℕ} (hba : b ≤ a) :
    ((a : ℝ) / b) ^ b ≤ (a.choose b : ℝ) := by
  rcases eq_zero_or_pos b with rfl | hb_pos
  · simp
  have hbR : (0 : ℝ) < b := by positivity
  have hfactR : (0 : ℝ) < b.factorial := by positivity
  have habR : (b : ℝ) ≤ a := by exact_mod_cast hba
  have hcast := choose_mul_factorial_eq_desc a b
  suffices hprod : ((a : ℝ) / b) ^ b * (b.factorial : ℝ) ≤ ((a.descFactorial b : ℕ) : ℝ) by
    nlinarith only [hcast, hprod, hfactR]
  have hbfact : ((b.factorial : ℕ) : ℝ) = ∏ i ∈ Finset.range b, ((b : ℝ) - i) := by
    rw [← Nat.descFactorial_self b, descFactorial_cast_eq_prod]
  have hpow : ((a : ℝ) / b) ^ b = ∏ _i ∈ Finset.range b, ((a : ℝ) / b) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [descFactorial_cast_eq_prod, hbfact, hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · have : (i : ℝ) ≤ b := by exact_mod_cast (Finset.mem_range.mp hi).le
    exact mul_nonneg (by positivity) (by linarith only [this])
  · have : (i : ℝ) < b := by exact_mod_cast Finset.mem_range.mp hi
    rw [div_mul_eq_mul_div, div_le_iff₀ hbR]
    nlinarith only [habR, this, hbR]

private lemma choose_sub_div_choose_le_pow :
    ∀ {ℓ N m : ℕ}, ℓ ≤ m → m ≤ N →
      (((N - ℓ).choose (m - ℓ) : ℕ) : ℝ) / (N.choose m : ℝ) ≤ ((m : ℝ) / N) ^ ℓ
  | 0, N, m, _, hmN => by
    have hpos : (0 : ℝ) < (N.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hmN
    simp [div_self hpos.ne']
  | ℓ + 1, N, m, hℓm, hmN => by
    have hm_pos : 1 ≤ m := by omega
    have hN_pos : 1 ≤ N := by omega
    have hchoose_pos : (0 : ℝ) < (N.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hmN
    rcases eq_or_lt_of_le hN_pos with hN1 | hN2
    · obtain ⟨rfl, rfl, rfl⟩ : N = 1 ∧ m = 1 ∧ ℓ = 0 := by omega
      simp
    · have h1 : N.choose m * m = N * (N - 1).choose (m - 1) := by
        cases N with
        | zero => omega
        | succ N' =>
          cases m with
          | zero => omega
          | succ m' =>
            simp only [Nat.add_sub_cancel]
            linarith [Nat.add_one_mul_choose_eq N' m']
      have h1R : (N.choose m : ℝ) * m = (N : ℝ) * ((N - 1).choose (m - 1) : ℝ) := by
        exact_mod_cast h1
      have hprev_pos : (0 : ℝ) < ((N - 1).choose (m - 1) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega)
      have hN1_R : (0 : ℝ) < (N - 1 : ℕ) := by exact_mod_cast (show 0 < N - 1 by omega)
      have hN_R : (0 : ℝ) < N := by positivity
      rw [show N - (ℓ + 1) = (N - 1) - ℓ by omega, show m - (ℓ + 1) = (m - 1) - ℓ by omega]
      have ih := choose_sub_div_choose_le_pow (ℓ := ℓ) (N := N - 1) (m := m - 1)
        (by omega) (by omega)
      have hfrac : ((m - 1 : ℕ) : ℝ) / (N - 1 : ℕ) ≤ (m : ℝ) / N := by
        rw [div_le_div_iff₀ hN1_R hN_R, Nat.cast_sub hm_pos, Nat.cast_sub hN_pos]
        have : (m : ℝ) ≤ N := by exact_mod_cast hmN
        nlinarith only [this]
      have hstep := (div_le_iff₀ hprev_pos).mp
        (ih.trans (pow_le_pow_left₀ (by positivity) hfrac ℓ))
      rw [div_le_iff₀ hchoose_pos, pow_succ']
      calc
        (((N - 1 - ℓ).choose (m - 1 - ℓ) : ℕ) : ℝ)
          ≤ ((m : ℝ) / N) ^ ℓ * ((N - 1).choose (m - 1) : ℝ) := hstep
        _ = ((m : ℝ) / N) ^ ℓ * ((N.choose m : ℝ) * m / N) := by
          congr 1; rw [h1R, mul_div_cancel_left₀ _ hN_R.ne']
        _ = (m : ℝ) / N * ((m : ℝ) / N) ^ ℓ * (N.choose m : ℝ) := by ring

private lemma choose_sub_left_div_choose_le_exp {k A r : ℕ} (hrA : r + k ≤ A) :
    (((A - k).choose r : ℕ) : ℝ) / (A.choose r : ℝ) ≤ Real.exp (-((r : ℝ) * k / A)) := by
  rcases eq_zero_or_pos r with rfl | hr_pos
  · simp
  have hA_R : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  have hfact_pos : (0 : ℝ) < r.factorial := by positivity
  have hratio : (((A - k).choose r : ℕ) : ℝ) / (A.choose r : ℝ) =
      (((A - k).descFactorial r : ℕ) : ℝ) / ((A.descFactorial r : ℕ) : ℝ) := by
    rw [← choose_mul_factorial_eq_desc (A - k) r, ← choose_mul_factorial_eq_desc A r,
      mul_div_mul_right _ _ hfact_pos.ne']
  rw [hratio, descFactorial_cast_eq_prod, descFactorial_cast_eq_prod]
  have hden_pos : (0 : ℝ) < ∏ i ∈ Finset.range r, ((A : ℝ) - i) :=
    Finset.prod_pos fun i hi ↦ by
      have : (i : ℝ) < A := by exact_mod_cast (show i < A by have := Finset.mem_range.mp hi; omega)
      linarith only [this]
  rw [div_le_iff₀ hden_pos]
  have hexp : (1 - (k : ℝ) / A) ^ r ≤ Real.exp (-((r : ℝ) * k / A)) := by
    have h0 : 0 ≤ 1 - (k : ℝ) / A := by
      rw [sub_nonneg, div_le_one hA_R]; exact_mod_cast (show k ≤ A by omega)
    calc
      (1 - (k : ℝ) / A) ^ r
        ≤ (Real.exp (-((k : ℝ) / A))) ^ r :=
          pow_le_pow_left₀ h0 (by linarith [Real.add_one_le_exp (-((k : ℝ) / A))]) r
      _ = Real.exp (-((r : ℝ) * k / A)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hprod_le : ∏ i ∈ Finset.range r, (((A - k : ℕ) : ℝ) - i) ≤
      (1 - (k : ℝ) / A) ^ r * ∏ i ∈ Finset.range r, ((A : ℝ) - i) := by
    rw [show (1 - (k : ℝ) / A) ^ r = ∏ _i ∈ Finset.range r, (1 - (k : ℝ) / A) by
        rw [Finset.prod_const, Finset.card_range], ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) (fun i hi ↦ ?_)
    · have : (i : ℝ) ≤ (A - k : ℕ) := by
        exact_mod_cast (show i ≤ A - k by have := Finset.mem_range.mp hi; omega)
      linarith only [this]
    · rw [Nat.cast_sub (show k ≤ A by omega)]
      have hfrac : 0 ≤ (k : ℝ) / A * i := by positivity
      have expand : (1 - (k : ℝ) / A) * ((A : ℝ) - i) = (A : ℝ) - k - i + (k : ℝ) / A * i := by
        field_simp; ring
      linarith only [hfrac, expand]
  exact hprod_le.trans (mul_le_mul_of_nonneg_right hexp hden_pos.le)

/-- Elementary upper bound $\binom{\binom{2m}{2}}{m} \le \exp(m \log m + \log(2e) m)$ for
$m \ge 1$. -/
theorem choose_choose_two_mul_le_exp {m : ℕ} (hm : 1 ≤ m) :
    ((Nat.choose (Nat.choose (2 * m) 2) m : ℕ) : ℝ) ≤
      Real.exp ((m : ℝ) * Real.log m + Real.log (2 * Real.exp 1) * m) := by
  have hmR : (0 : ℝ) < m := by positivity
  have h2e : (0 : ℝ) < 2 * Real.exp 1 := by positivity
  have hch2 : ((2 * m).choose 2 : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by
    have hnat : (2 * m).choose 2 ≤ 2 * m ^ 2 := by
      rw [Nat.choose_two_right]
      have : 2 * m * (2 * m - 1) ≤ 4 * m ^ 2 :=
        (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_eq (by ring)
      omega
    exact_mod_cast hnat
  calc
    (((2 * m).choose 2).choose m : ℝ)
      ≤ (Real.exp 1 * ((2 * m).choose 2 : ℝ) / m) ^ m := choose_le_exp_mul_div_pow hm
    _ ≤ (Real.exp 1 * (2 * (m : ℝ) ^ 2) / m) ^ m := by gcongr
    _ = ((2 * Real.exp 1) * m) ^ m := by congr 1; field_simp
    _ = Real.exp (Real.log (((2 * Real.exp 1) * m) ^ m)) := (Real.exp_log (by positivity)).symm
    _ = Real.exp ((m : ℝ) * Real.log m + Real.log (2 * Real.exp 1) * m) := by
      congr 1; rw [Real.log_pow, Real.log_mul h2e.ne' hmR.ne']; ring

/-! ### Combinatorial counting on labeled simple graphs -/

section CombinatorialCounting

open scoped Finset

attribute [local instance 10] Classical.propDecidable

/-- The finset of all off-diagonal unordered vertex pairs on `Fin n`. -/
private noncomputable def offDiagPairs (n : ℕ) : Finset (Sym2 (Fin n)) :=
  (⊤ : SimpleGraph (Fin n)).edgeFinset

private lemma card_offDiagPairs (n : ℕ) : #(offDiagPairs n) = n.choose 2 := by
  rw [offDiagPairs, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

private lemma mem_offDiagPairs_iff {n : ℕ} {e : Sym2 (Fin n)} :
    e ∈ offDiagPairs n ↔ ¬ e.IsDiag := by simp [offDiagPairs]

/-- The finset `ℬ_m` of all simple graphs on `Fin n` with `m` edges. -/
private noncomputable def labeledGraphsWithEdges (n m : ℕ) : Finset (SimpleGraph (Fin n)) :=
  ((offDiagPairs n).powersetCard m).image
    (fun E : Finset (Sym2 (Fin n)) ↦ SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n))))

private lemma edgeSet_fromEdgeSet_of_subset_offDiag {n : ℕ} {E : Finset (Sym2 (Fin n))}
    (hE : E ⊆ offDiagPairs n) :
    (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).edgeSet = (E : Set (Sym2 (Fin n))) := by
  rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
  exact fun _ he ↦ mem_offDiagPairs_iff.mp (hE he)

private lemma edgeFinset_fromEdgeSet_of_subset_offDiag {n : ℕ} {E : Finset (Sym2 (Fin n))}
    (hE : E ⊆ offDiagPairs n) :
    (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).edgeFinset = E := by
  rw [← Finset.coe_inj, SimpleGraph.coe_edgeFinset, edgeSet_fromEdgeSet_of_subset_offDiag hE]

private lemma fromEdgeSet_inj_of_subset_offDiag {n : ℕ} {E₁ E₂ : Finset (Sym2 (Fin n))}
    (h₁ : E₁ ⊆ offDiagPairs n) (h₂ : E₂ ⊆ offDiagPairs n)
    (hEq : SimpleGraph.fromEdgeSet (E₁ : Set (Sym2 (Fin n))) =
      SimpleGraph.fromEdgeSet (E₂ : Set (Sym2 (Fin n)))) : E₁ = E₂ := by
  have hset := congrArg SimpleGraph.edgeSet hEq
  rwa [edgeSet_fromEdgeSet_of_subset_offDiag h₁,
    edgeSet_fromEdgeSet_of_subset_offDiag h₂, Finset.coe_inj] at hset

private lemma ncard_edgeSet_eq_card_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.edgeSet.ncard = #G.edgeFinset := by
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]

private lemma mem_labeledGraphsWithEdges_iff {n m : ℕ} {G : SimpleGraph (Fin n)} :
    G ∈ labeledGraphsWithEdges n m ↔ G.edgeSet.ncard = m := by
  rw [labeledGraphsWithEdges, Finset.mem_image]
  constructor
  · rintro ⟨E, hE, rfl⟩
    rw [Finset.mem_powersetCard] at hE
    rw [edgeSet_fromEdgeSet_of_subset_offDiag hE.1, Set.ncard_coe_finset, hE.2]
  · intro hG
    refine ⟨G.edgeFinset, Finset.mem_powersetCard.mpr ⟨SimpleGraph.edgeFinset_mono le_top, ?_⟩,
      by rw [SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]⟩
    rw [← ncard_edgeSet_eq_card_edgeFinset, hG]

private lemma card_labeledGraphsWithEdges (n m : ℕ) :
    #(labeledGraphsWithEdges n m) = (n.choose 2).choose m := by
  rw [labeledGraphsWithEdges, Finset.card_image_of_injOn, Finset.card_powersetCard,
    card_offDiagPairs]
  intro E₁ hE₁ E₂ hE₂ hEq
  exact fromEdgeSet_inj_of_subset_offDiag (Finset.mem_powersetCard.mp hE₁).1
    (Finset.mem_powersetCard.mp hE₂).1 hEq

/-- All off-diagonal edges on `Fin n` incident to vertex `v`. -/
private noncomputable def incidentOffDiagPairs {n : ℕ} (v : Fin n) : Finset (Sym2 (Fin n)) :=
  (Finset.univ.erase v).image (fun u ↦ s(v, u))

private lemma subset_offDiagPairs_incident {n : ℕ} (v : Fin n) :
    incidentOffDiagPairs v ⊆ offDiagPairs n := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨u, hu, rfl⟩
  rw [mem_offDiagPairs_iff, Sym2.mk_isDiag_iff]
  exact (Finset.mem_erase.mp hu).1.symm

private lemma mk_sym2_left_inj {n : ℕ} (v : Fin n) : Function.Injective (fun u : Fin n ↦ s(v, u)) :=
  fun _ _ h ↦ by rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

private lemma card_incidentOffDiagPairs {n : ℕ} (v : Fin n) :
    #(incidentOffDiagPairs v) = n - 1 := by
  rw [incidentOffDiagPairs, Finset.card_image_of_injective _ (mk_sym2_left_inj v),
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

private lemma card_sdiff_incidentOffDiagPairs {n : ℕ} (v : Fin n) :
    #(offDiagPairs n \ incidentOffDiagPairs v) = (n - 1).choose 2 := by
  rw [Finset.card_sdiff_of_subset (subset_offDiagPairs_incident v), card_offDiagPairs,
    card_incidentOffDiagPairs]
  rcases n with _ | k
  · simp
  · simp only [Nat.add_sub_cancel]
    have hpas : (k + 1).choose 2 = k + k.choose 2 := by simpa using Nat.choose_succ_succ' k 1
    omega

private lemma degree_eq_card_inter_incident {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    G.degree v = #(G.edgeFinset ∩ incidentOffDiagPairs v) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hbij : (G.neighborFinset v).image (fun u ↦ s(v, u)) =
      G.edgeFinset ∩ incidentOffDiagPairs v := by
    ext e
    simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, Finset.mem_inter,
      SimpleGraph.mem_edgeFinset, incidentOffDiagPairs, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨u, huv, h⟩ ↦ h ▸ ⟨huv, u, huv.ne.symm, rfl⟩,
      fun ⟨he, u, _, h⟩ ↦ ⟨u, by subst h; rwa [SimpleGraph.mem_edgeSet] at he, h⟩⟩
  rw [← hbij, Finset.card_image_of_injective _ (mk_sym2_left_inj v)]

/-- Exact upper bound on the number of graphs in `ℬ_m` on `Fin n` in which vertex `v` has
degree `d`. -/
private lemma card_filter_degree_eq_le {n m d : ℕ} (v : Fin n) :
    #{G ∈ labeledGraphsWithEdges n m | G.degree v = d} ≤
      (n - 1).choose d * ((n - 1).choose 2).choose (m - d) := by
  set I := incidentOffDiagPairs v
  set R := offDiagPairs n \ I
  let φ : Finset (Sym2 (Fin n)) × Finset (Sym2 (Fin n)) → SimpleGraph (Fin n) :=
    fun p ↦ SimpleGraph.fromEdgeSet ((p.1 ∪ p.2 : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))
  have hsub : {G ∈ labeledGraphsWithEdges n m | G.degree v = d} ⊆
      (I.powersetCard d ×ˢ R.powersetCard (m - d)).image φ := by
    intro G hG
    rw [Finset.mem_filter, mem_labeledGraphsWithEdges_iff] at hG
    have hE_sub : G.edgeFinset ⊆ offDiagPairs n := SimpleGraph.edgeFinset_mono le_top
    have hcardE : #G.edgeFinset = m := by rw [← ncard_edgeSet_eq_card_edgeFinset, hG.1]
    have hdeg : #(G.edgeFinset ∩ I) = d := (degree_eq_card_inter_incident G v).symm.trans hG.2
    refine Finset.mem_image.mpr ⟨(G.edgeFinset ∩ I, G.edgeFinset \ I),
      Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hdeg⟩,
        Finset.mem_powersetCard.mpr ⟨fun e he ↦
          Finset.mem_sdiff.mpr ⟨hE_sub (Finset.mem_sdiff.mp he).1, (Finset.mem_sdiff.mp he).2⟩,
          by rw [Finset.card_sdiff, Finset.inter_comm I, hdeg, hcardE]⟩⟩, ?_⟩
    have hunion : G.edgeFinset ∩ I ∪ G.edgeFinset \ I = G.edgeFinset := by
      ext e; by_cases heI : e ∈ I <;> simp
    dsimp only [φ]
    rw [hunion, SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]
  calc
    #{G ∈ labeledGraphsWithEdges n m | G.degree v = d}
      ≤ #((I.powersetCard d ×ˢ R.powersetCard (m - d)).image φ) := Finset.card_le_card hsub
    _ ≤ #(I.powersetCard d ×ˢ R.powersetCard (m - d)) := Finset.card_image_le
    _ = (n - 1).choose d * ((n - 1).choose 2).choose (m - d) := by
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
        card_incidentOffDiagPairs, card_sdiff_incidentOffDiagPairs]

/-- Number of graphs in `ℬ_m` on `Fin n` containing `H.map f` for a fixed embedding `f`. -/
private lemma card_filter_map_le {k n m : ℕ} (H : SimpleGraph (Fin k)) (f : Fin k ↪ Fin n)
    (hℓm : H.edgeSet.ncard ≤ m) :
    #{G ∈ labeledGraphsWithEdges n m | H.map f ≤ G} =
      (n.choose 2 - H.edgeSet.ncard).choose (m - H.edgeSet.ncard) := by
  let E₀ : Finset (Sym2 (Fin n)) := (H.map f).edgeFinset
  have hE₀_sub : E₀ ⊆ offDiagPairs n := SimpleGraph.edgeFinset_mono le_top
  have hE₀_card : #E₀ = H.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset, H.edgeSet_map f,
      Set.ncard_image_of_injective _ f.sym2Map.injective]
  have hbij : {G ∈ labeledGraphsWithEdges n m | H.map f ≤ G} =
      (((offDiagPairs n).powersetCard m).filter (E₀ ⊆ ·)).image
        (fun E : Finset (Sym2 (Fin n)) ↦ SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))) := by
    ext G
    simp only [Finset.mem_filter, labeledGraphsWithEdges, Finset.mem_image, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨E, ⟨hE_sub, hE_card⟩, rfl⟩, hle⟩
      have hsub := SimpleGraph.edgeFinset_mono hle
      rw [edgeFinset_fromEdgeSet_of_subset_offDiag hE_sub] at hsub
      exact ⟨E, ⟨⟨hE_sub, hE_card⟩, hsub⟩, rfl⟩
    · rintro ⟨E, ⟨⟨hE_sub, hE_card⟩, hE₀E⟩, rfl⟩
      refine ⟨⟨E, ⟨hE_sub, hE_card⟩, rfl⟩, ?_⟩
      rw [← SimpleGraph.edgeSet_subset_edgeSet, edgeSet_fromEdgeSet_of_subset_offDiag hE_sub,
        ← SimpleGraph.coe_edgeFinset]
      exact Finset.coe_subset.mpr hE₀E
  rw [hbij, Finset.card_image_of_injOn,
    Finset.card_filter_powersetCard_subset E₀ (offDiagPairs n) m hE₀_sub (hE₀_card ▸ hℓm),
    card_offDiagPairs, hE₀_card]
  intro E₁ hE₁ E₂ hE₂ hEq
  exact fromEdgeSet_inj_of_subset_offDiag
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hE₁).1).1
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hE₂).1).1 hEq

/-- Upper bound on the number of graphs in `ℬ_m` containing a copy of some graph in a finite
slice `S` of `ℓ`-edge graphs. -/
private lemma card_filter_contains_slice_le {n m ℓ : ℕ}
    (S : Finset (Σ k : ℕ, SimpleGraph (Fin k)))
    (hS_edges : ∀ H ∈ S, H.2.edgeSet.ncard = ℓ) (hℓm : ℓ ≤ m) :
    #{G ∈ labeledGraphsWithEdges n m | ∃ H ∈ S, H.2 ⊑ G} ≤
      ∑ H ∈ S, n ^ H.1 * (n.choose 2 - ℓ).choose (m - ℓ) := by
  have hsub : {G ∈ labeledGraphsWithEdges n m | ∃ H ∈ S, H.2 ⊑ G} ⊆
      S.biUnion (fun H ↦ (Finset.univ : Finset (Fin H.1 ↪ Fin n)).biUnion
        (fun f ↦ {G ∈ labeledGraphsWithEdges n m | H.2.map f ≤ G})) := by
    intro G hG
    rcases Finset.mem_filter.mp hG with ⟨hGm, H, hHS, hcont⟩
    rcases SimpleGraph.isContained_iff_exists_le_comap.mp hcont with ⟨f, hf⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨H, hHS, f, hGm, SimpleGraph.map_le_iff_le_comap.mpr hf⟩
  calc
    #{G ∈ labeledGraphsWithEdges n m | ∃ H ∈ S, H.2 ⊑ G}
      ≤ #(S.biUnion (fun H ↦ (Finset.univ : Finset (Fin H.1 ↪ Fin n)).biUnion
          (fun f ↦ {G ∈ labeledGraphsWithEdges n m | H.2.map f ≤ G}))) :=
        Finset.card_le_card hsub
    _ ≤ ∑ H ∈ S, #((Finset.univ : Finset (Fin H.1 ↪ Fin n)).biUnion
          (fun f ↦ {G ∈ labeledGraphsWithEdges n m | H.2.map f ≤ G})) :=
        Finset.card_biUnion_le
    _ ≤ ∑ H ∈ S, ∑ f : Fin H.1 ↪ Fin n, #{G ∈ labeledGraphsWithEdges n m | H.2.map f ≤ G} := by
        gcongr with H; exact Finset.card_biUnion_le
    _ = ∑ H ∈ S, Fintype.card (Fin H.1 ↪ Fin n) * (n.choose 2 - ℓ).choose (m - ℓ) := by
        refine Finset.sum_congr rfl fun H hH ↦ ?_
        have hℓ := hS_edges H hH
        have hsum : ∀ f : Fin H.1 ↪ Fin n,
            #{G ∈ labeledGraphsWithEdges n m | H.2.map f ≤ G} = (n.choose 2 - ℓ).choose (m - ℓ) :=
          fun f ↦ by rw [card_filter_map_le H.2 f (hℓ ▸ hℓm), hℓ]
        simp [hsum]
    _ ≤ ∑ H ∈ S, n ^ H.1 * (n.choose 2 - ℓ).choose (m - ℓ) := by
        gcongr with H
        rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
        exact Nat.descFactorial_le_pow n H.1

/-- From any finset `S` of simple graphs on `Fin n`, whenever `k * n! ≤ #S`, there exists a
pairwise non-isomorphic subset `T ⊆ S` of exact cardinality `k`. -/
private lemma exists_pairwise_noniso_subset {n k : ℕ} (S : Finset (SimpleGraph (Fin n)))
    (hk : k * n.factorial ≤ #S) :
    ∃ T ⊆ S, #T = k ∧ ∀ G₁ ∈ T, ∀ G₂ ∈ T, G₁ ≠ G₂ → IsEmpty (G₁ ≃g G₂) := by
  suffices hall : ∀ (s : ℕ) (U : Finset (SimpleGraph (Fin n))), #U = s →
      ∃ R ⊆ U, #U ≤ #R * n.factorial ∧
        ∀ G₁ ∈ R, ∀ G₂ ∈ R, G₁ ≠ G₂ → IsEmpty (G₁ ≃g G₂) by
    obtain ⟨R, hRU, hcardR, hnoniso⟩ := hall #S S rfl
    obtain ⟨T, hTR, hTcard⟩ := Finset.exists_subset_card_eq
      (Nat.le_of_mul_le_mul_right (hk.trans hcardR) (Nat.factorial_pos n))
    exact ⟨T, hTR.trans hRU, hTcard, fun G₁ h₁ G₂ h₂ hne ↦ hnoniso G₁ (hTR h₁) G₂ (hTR h₂) hne⟩
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro U hnU
    rcases U.eq_empty_or_nonempty with rfl | ⟨G₀, hG₀⟩
    · exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
    · let isoSet : Finset (SimpleGraph (Fin n)) :=
        (Finset.univ : Finset (Equiv.Perm (Fin n))).image (fun σ ↦ G₀.map σ.toEmbedding)
      have hG₀_iso : G₀ ∈ isoSet := Finset.mem_image.mpr
        ⟨Equiv.refl (Fin n), Finset.mem_univ _, by ext u v; simp⟩
      have hcard_iso : #isoSet ≤ n.factorial :=
        Finset.card_image_le.trans_eq
          (by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin])
      have hinter_pos : 0 < #(U ∩ isoSet) :=
        Finset.card_pos.mpr ⟨G₀, Finset.mem_inter.mpr ⟨hG₀, hG₀_iso⟩⟩
      have hsum_U := Finset.card_sdiff_add_card_inter U isoSet
      obtain ⟨R', hR'U', hcardR', hnoniso'⟩ := ih #(U \ isoSet) (by omega) (U \ isoSet) rfl
      have hG₀_notMem : G₀ ∉ R' := fun h ↦ (Finset.mem_sdiff.mp (hR'U' h)).2 hG₀_iso
      refine ⟨insert G₀ R', fun G hG ↦ (Finset.mem_insert.mp hG).elim (· ▸ hG₀)
          (fun h ↦ (Finset.mem_sdiff.mp (hR'U' h)).1), ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hG₀_notMem, add_one_mul, ← hsum_U]
        exact add_le_add hcardR'
          ((Finset.card_le_card Finset.inter_subset_right).trans hcard_iso)
      · intro G₁ h₁ G₂ h₂ hne
        have hno_iso_G₀ : ∀ G ∈ R', IsEmpty (G₀ ≃g G) := fun G hG ↦ ⟨fun e ↦
          (Finset.mem_sdiff.mp (hR'U' hG)).2 <| Finset.mem_image.mpr ⟨e.toEquiv, Finset.mem_univ _,
            by ext u v
               simp only [SimpleGraph.map_adj, Equiv.toEmbedding_apply]
               exact ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ ha ▸ hb ▸ e.map_rel_iff.mpr hab, fun hGu ↦
                 ⟨e.symm u, e.symm v, e.symm.map_rel_iff.mpr hGu,
                   e.apply_symm_apply u, e.apply_symm_apply v⟩⟩⟩⟩
        rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
          rcases Finset.mem_insert.mp h₂ with rfl | h₂'
        · exact (hne rfl).elim
        · exact hno_iso_G₀ G₂ h₂'
        · exact ⟨fun e ↦ (hno_iso_G₀ G₁ h₁').false e.symm⟩
        · exact hnoniso' G₁ h₁' G₂ h₂' hne

end CombinatorialCounting

/-! ### Analytic bounds and inductive step -/

section AnalyticStep

open Filter Asymptotics
open scoped Finset

attribute [local instance 10] Classical.propDecidable

/-- Threshold predicate collecting the asymptotic large-`m` conditions needed at step `m` with
constant `C = 100`. -/
private def GoodThreshold (m : ℕ) : Prop :=
  100 ≤ m ∧
  100 ≤ Real.log m ∧
  10 ≤ Real.log (Real.log m) ∧
  2 * (m : ℝ) ≤ Real.exp ((m : ℝ) ^ (1 / 4 : ℝ) * Real.log (Real.log m))

private lemma cube_div_six_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 3 / 6 ≤ Real.exp x := by
  have h := Real.pow_div_factorial_le_exp x hx 3
  norm_num [Nat.factorial] at h
  exact h

private lemma mul_log_sq_le_of_log_ge {x : ℝ} (hx : 0 < x) (h : 100 ≤ Real.log x) :
    16 * (Real.log x) ^ 2 ≤ x := by
  have h3 : (Real.log x) ^ 3 / 6 ≤ x :=
    (cube_div_six_le_exp (by linarith)).trans_eq (Real.exp_log hx)
  have hdiff : 0 ≤ (Real.log x) ^ 2 * (Real.log x - 96) := mul_nonneg (sq_nonneg _) (by linarith)
  linarith

private lemma hundred_mul_log_le_of_log_ge {x : ℝ} (hx : 0 < x) (h : 100 ≤ Real.log x) :
    100 * Real.log x ≤ x := by
  have hsq := mul_log_sq_le_of_log_ge hx h
  nlinarith only [hsq, h]

private lemma eight_add_eight_mul_le_exp {t : ℝ} (ht : 10 ≤ t) :
    8 + 8 * t ≤ Real.exp t := by
  have h3 : t ^ 3 / 6 ≤ Real.exp t := cube_div_six_le_exp (by linarith)
  have hdiff : 0 ≤ t ^ 2 * (t - 10) := mul_nonneg (sq_nonneg t) (by linarith)
  nlinarith only [h3, hdiff, ht]

private lemma eventually_goodThreshold : ∀ᶠ m : ℕ in atTop, GoodThreshold m := by
  have hcast : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun m : ℕ ↦ Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hcast
  have hllog : Tendsto (fun m : ℕ ↦ Real.log (Real.log (m : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have h_o : (fun x : ℝ ↦ Real.log x) =o[atTop] (fun x : ℝ ↦ x ^ (1 / 4 : ℝ)) :=
    isLittleO_log_rpow_atTop (by norm_num)
  have h_ev := hcast.eventually (h_o.bound (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [eventually_ge_atTop 100, hlog.eventually_ge_atTop 100,
    hllog.eventually_ge_atTop 10, h_ev] with m hm100 hlog100 hllog10 hbound
  have hm_pos : (0 : ℝ) < m := by positivity
  have hnorm : Real.log (m : ℝ) ≤ 1 * (m : ℝ) ^ (1 / 4 : ℝ) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ Real.log m),
      abs_of_nonneg (Real.rpow_nonneg hm_pos.le _)] using hbound
  have hlog2 : Real.log 2 ≤ 1 :=
    (Real.log_le_iff_le_exp (by norm_num)).mpr Real.exp_one_gt_two.le
  have hexp_arg : Real.log (2 * (m : ℝ)) ≤ (m : ℝ) ^ (1 / 4 : ℝ) * Real.log (Real.log (m : ℝ)) := by
    rw [Real.log_mul (by norm_num) hm_pos.ne']
    nlinarith only [hnorm, hlog100, hllog10, hlog2]
  exact ⟨hm100, hlog100, hllog10,
    (Real.exp_log (by positivity)).symm.trans_le (Real.exp_le_exp.mpr hexp_arg)⟩

private lemma vertex_and_pair_bounds {m n : ℕ} (hgood : GoodThreshold m)
    (hn : n = ⌊(m : ℝ) / Real.log m⌋₊) :
    100 ≤ n ∧ (48 / 100 : ℝ) * ((m : ℝ) / Real.log m) ^ 2 ≤ (n.choose 2 : ℝ) ∧
      (n : ℝ) ≤ (m : ℝ) / Real.log m ∧ (99 / 100 : ℝ) * ((m : ℝ) / Real.log m) ≤ (n : ℝ) ∧
      (98 / 100 : ℝ) * ((n : ℝ) ^ 2 / 2) ≤ (n.choose 2 : ℝ) ∧
      (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 ∧
      m ≤ (n - 1).choose 2 ∧ m ≤ n.choose 2 := by
  subst hn
  rcases hgood with ⟨hm100, hlog100, _, _⟩
  have hm_pos : (0 : ℝ) < m := by positivity
  have hlog_pos : (0 : ℝ) < Real.log m := by linarith only [hlog100]
  have hm_ge_log_sq : 16 * (Real.log m) ^ 2 ≤ m := mul_log_sq_le_of_log_ge hm_pos hlog100
  have hdiv_ge_100 : (100 : ℝ) ≤ (m : ℝ) / Real.log m :=
    (le_div_iff₀ hlog_pos).mpr (hundred_mul_log_le_of_log_ge hm_pos hlog100)
  set n := ⌊(m : ℝ) / Real.log m⌋₊
  have hn_ge_100 : 100 ≤ n := Nat.le_floor hdiv_ge_100
  have hn_le : (n : ℝ) ≤ (m : ℝ) / Real.log m := Nat.floor_le (by positivity)
  have hn_99 : (99 / 100 : ℝ) * ((m : ℝ) / Real.log m) ≤ (n : ℝ) := by
    linarith only [hdiv_ge_100, Nat.sub_one_lt_floor ((m : ℝ) / Real.log m)]
  have hn_R_ge : (100 : ℝ) ≤ n := by exact_mod_cast hn_ge_100
  have hch2_eq : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have h2 : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
    have h2R : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h2
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h2R
    linarith only [h2R]
  have hch2_ub : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by nlinarith only [hch2_eq, hn_R_ge]
  have hch2_lb : (98 / 100 : ℝ) * ((n : ℝ) ^ 2 / 2) ≤ (n.choose 2 : ℝ) := by
    nlinarith only [hch2_eq, hn_R_ge]
  have hN_lb : (48 / 100 : ℝ) * ((m : ℝ) / Real.log m) ^ 2 ≤ (n.choose 2 : ℝ) := by
    have h1 := pow_le_pow_left₀ (by positivity) hn_99 2
    nlinarith only [h1, hch2_lb]
  have hm_le_n1_ch2 : m ≤ (n - 1).choose 2 := by
    have hn1_ch2_eq : ((n - 1).choose 2 : ℝ) = ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 := by
      have h2 : 2 * (n - 1).choose 2 = (n - 1) * (n - 1 - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (n - 1)).two_dvd]
      have h2R : (2 : ℝ) * ((n - 1).choose 2 : ℝ) =
          ((n - 1 : ℕ) : ℝ) * ((n - 1 - 1 : ℕ) : ℝ) := by exact_mod_cast h2
      rw [show n - 1 - 1 = n - 2 by omega, Nat.cast_sub (by omega : 1 ≤ n),
        Nat.cast_sub (by omega : 2 ≤ n)] at h2R
      norm_num at h2R
      linarith only [h2R]
    suffices hR : (m : ℝ) ≤ ((n - 1).choose 2 : ℝ) by exact_mod_cast hR
    have hn_sq : (9 / 10 : ℝ) * ((m : ℝ) / Real.log m) ^ 2 ≤ ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
      have h3 : ((98 / 100 : ℝ) * n) * ((98 / 100 : ℝ) * n) ≤ ((n : ℝ) - 1) * ((n : ℝ) - 2) :=
        mul_le_mul (by linarith only [hn_R_ge]) (by linarith only [hn_R_ge])
          (by positivity) (by linarith only [hn_R_ge])
      have h4 := pow_le_pow_left₀ (by positivity) hn_99 2
      nlinarith only [h3, h4]
    have hmul : 16 * (m : ℝ) ≤ ((m : ℝ) / Real.log m) ^ 2 := by
      rw [show ((m : ℝ) / Real.log m) ^ 2 = (m : ℝ) * ((m : ℝ) / (Real.log m) ^ 2) by field_simp]
      have hdiv : (16 : ℝ) ≤ (m : ℝ) / (Real.log m) ^ 2 :=
        (le_div_iff₀ (by positivity)).mpr hm_ge_log_sq
      nlinarith only [hdiv, hm_pos]
    linarith only [hn1_ch2_eq, hn_sq, hmul]
  exact ⟨hn_ge_100, hN_lb, hn_le, hn_99, hch2_lb, hch2_ub, hm_le_n1_ch2,
    hm_le_n1_ch2.trans (Nat.choose_le_choose 2 (by omega))⟩

private lemma card_degree_eq_le_rpow {m n d : ℕ} (hgood : GoodThreshold m)
    (hn : n = ⌊(m : ℝ) / Real.log m⌋₊) (v : Fin n) (hd : (d : ℝ) ≤ Real.log m / 50) :
    (#{G ∈ labeledGraphsWithEdges n m | G.degree v = d} : ℝ) ≤
      ((n.choose 2).choose m : ℝ) * (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨hn_ge_100, _, hn_le, hn_99, hch2_lb, hch2_ub, hm_le_n1_ch2, hm_le_n_ch2⟩ :=
    vertex_and_pair_bounds hgood hn
  rcases hgood with ⟨hm100, hlog100, _, _⟩
  have hm_pos : (0 : ℝ) < m := by positivity
  have hlog_pos : (0 : ℝ) < Real.log m := by linarith only [hlog100]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn_R_ge : (100 : ℝ) ≤ n := by exact_mod_cast hn_ge_100
  set N := n.choose 2
  have hN_pos : (0 : ℝ) < N := by
    exact_mod_cast (lt_of_lt_of_le (by omega : 0 < m) hm_le_n_ch2)
  have hBM_pos : (0 : ℝ) < (N.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hm_le_n_ch2
  have hm_ge_100_log : 100 * Real.log m ≤ m := hundred_mul_log_le_of_log_ge hm_pos hlog100
  have hn_ge_15_log : 15 * Real.log m ≤ n := by
    have hdiv : 16 * Real.log m ≤ (m : ℝ) / Real.log m := by
      rw [le_div_iff₀ hlog_pos, mul_assoc, ← sq]; exact mul_log_sq_le_of_log_ge hm_pos hlog100
    linarith only [hn_99, hdiv]
  have hd_le_m : d ≤ m := by
    exact_mod_cast (show (d : ℝ) ≤ m by linarith only [hd, hm_ge_100_log, hlog_pos])
  have hd_le_n1 : d ≤ n - 1 := by
    have : (d : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; linarith only [hd, hn_ge_15_log, hn_R_ge]
    exact_mod_cast this
  have hN_sub : (n - 1).choose 2 = N - (n - 1) := by
    dsimp only [N]
    rcases n with _ | k
    · omega
    · simp only [Nat.add_sub_cancel]
      have hpas : (k + 1).choose 2 = k + k.choose 2 := by simpa using Nat.choose_succ_succ' k 1
      omega
  have hcard_le : (#{G ∈ labeledGraphsWithEdges n m | G.degree v = d} : ℝ) ≤
      ((n - 1).choose d : ℝ) * (((N - (n - 1)).choose (m - d) : ℕ) : ℝ) := by
    rw [← hN_sub]; exact_mod_cast card_filter_degree_eq_le v
  have hm_sub_le : (m - d) + (n - 1 - d) ≤ N - d := by
    have : m ≤ N - (n - 1) := by rwa [← hN_sub]
    omega
  have hNd_pos : (0 : ℝ) < ((N - d).choose (m - d) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m - d ≤ N - d)
  have hsplit1 : (((N - d).choose (m - d) : ℕ) : ℝ) / (N.choose m : ℝ) ≤ ((m : ℝ) / N) ^ d :=
    choose_sub_div_choose_le_pow hd_le_m hm_le_n_ch2
  have hsplit2 : (((N - (n - 1)).choose (m - d) : ℕ) : ℝ) / (((N - d).choose (m - d) : ℕ) : ℝ) ≤
      Real.exp (-(((m - d : ℕ) : ℝ) * ((n - 1 - d : ℕ) : ℝ) / ((N - d : ℕ) : ℝ))) := by
    rw [show N - (n - 1) = (N - d) - (n - 1 - d) by omega]
    exact choose_sub_left_div_choose_le_exp hm_sub_le
  have hexp_bound : 19 / 10 * Real.log m ≤
      ((m - d : ℕ) : ℝ) * ((n - 1 - d : ℕ) : ℝ) / ((N - d : ℕ) : ℝ) := by
    have hmd : (99 / 100 : ℝ) * m ≤ ((m - d : ℕ) : ℝ) := by
      rw [Nat.cast_sub hd_le_m]; linarith only [hd, hm_ge_100_log, hlog_pos]
    have hn1d : (96 / 100 : ℝ) * n ≤ ((n - 1 - d : ℕ) : ℝ) := by
      rw [show n - 1 - d = n - (1 + d) by omega, Nat.cast_sub (by omega : 1 + d ≤ n),
        Nat.cast_add, Nat.cast_one]
      linarith only [hd, hn_ge_15_log, hn_R_ge]
    have hNd_ub : ((N - d : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 2 :=
      le_trans (by exact_mod_cast Nat.sub_le N d) hch2_ub
    rw [le_div_iff₀ (by exact_mod_cast (show 0 < N - d by omega))]
    have h1 := mul_le_mul_of_nonneg_left hNd_ub (show (0 : ℝ) ≤ 19 / 10 * Real.log m by positivity)
    have h2 : (19 / 10 * Real.log m) * ((n : ℝ) ^ 2 / 2) ≤
        ((99 / 100 : ℝ) * m) * ((96 / 100 : ℝ) * n) := by
      have hsq_le : Real.log m * (n : ℝ) ^ 2 ≤ (m : ℝ) * n := by
        calc Real.log m * (n : ℝ) ^ 2 = ((n : ℝ) * Real.log m) * n := by ring
          _ ≤ (m : ℝ) * n := mul_le_mul_of_nonneg_right ((le_div_iff₀ hlog_pos).mp hn_le) hn_pos.le
      nlinarith only [hsq_le, hm_pos, hn_pos]
    exact (h1.trans h2).trans (mul_le_mul hmd hn1d (by positivity) (by positivity))
  have hsplit2' : (((N - (n - 1)).choose (m - d) : ℕ) : ℝ) / (((N - d).choose (m - d) : ℕ) : ℝ) ≤
      Real.exp (-(19 / 10 * Real.log m)) :=
    hsplit2.trans (Real.exp_le_exp.mpr (by linarith only [hexp_bound]))
  have hfactor1 : ((n - 1).choose d : ℝ) * ((m : ℝ) / N) ^ d ≤
      Real.exp (4 / 10 * Real.log m) := by
    have hn1_le_n : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    have hxm_ub : (n : ℝ) * m / N ≤ 21 / 10 * Real.log m := by
      rw [div_le_iff₀ hN_pos]
      have hN_lb : (49 / 100 : ℝ) * (n : ℝ) ^ 2 ≤ N := by linarith only [hch2_lb]
      have h99 : (99 / 100 : ℝ) * m ≤ (n : ℝ) * Real.log m := by
        have hmul := mul_le_mul_of_nonneg_right hn_99 hlog_pos.le
        rwa [mul_assoc, div_mul_cancel₀ _ hlog_pos.ne'] at hmul
      have hmn : (n : ℝ) * m ≤ (100 / 99 : ℝ) * (n : ℝ) ^ 2 * Real.log m := by
        nlinarith only [h99, hn_pos]
      have hcoef : (100 / 99 : ℝ) * (n : ℝ) ^ 2 * Real.log m ≤
          21 / 10 * Real.log m * ((49 / 100 : ℝ) * (n : ℝ) ^ 2) := by
        have hnn : 0 ≤ (n : ℝ) ^ 2 * Real.log m := by positivity
        nlinarith only [hnn]
      exact (hmn.trans hcoef).trans (mul_le_mul_of_nonneg_left hN_lb (by positivity))
    have h10_exp : (10 : ℝ) ≤ Real.exp 3 := by
      have h25 : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      calc (10 : ℝ) ≤ (5 / 2 : ℝ) ^ 3 := by norm_num
        _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h25.le 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    calc
      ((n - 1).choose d : ℝ) * ((m : ℝ) / N) ^ d
        ≤ (((n - 1 : ℕ) ^ d : ℝ) / d.factorial) * ((m : ℝ) / N) ^ d := by
          gcongr; exact Nat.choose_le_pow_div d (n - 1)
      _ ≤ (((n : ℝ) ^ d) / d.factorial) * ((m : ℝ) / N) ^ d := by gcongr
      _ = ((n : ℝ) * m / N) ^ d / d.factorial := by
          rw [div_mul_eq_mul_div, ← mul_pow, mul_div_assoc]
      _ ≤ (21 / 10 * Real.log m) ^ d / d.factorial := by gcongr
      _ = (10 : ℝ) ^ d * (((21 / 100 * Real.log m) ^ d) / d.factorial) := by
          rw [← mul_div_assoc, ← mul_pow]; congr 2; ring
      _ ≤ (Real.exp 3) ^ d * Real.exp (21 / 100 * Real.log m) := by
          gcongr; exact Real.pow_div_factorial_le_exp (21 / 100 * Real.log m) (by positivity) d
      _ = Real.exp ((d : ℝ) * 3 + 21 / 100 * Real.log m) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
      _ ≤ Real.exp (4 / 10 * Real.log m) := Real.exp_le_exp.mpr (by linarith only [hd])
  have hprod_ratio :
      ((n - 1).choose d : ℝ) * (((N - (n - 1)).choose (m - d) : ℕ) : ℝ) / (N.choose m : ℝ) ≤
        (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hid : ((n - 1).choose d : ℝ) * (((N - (n - 1)).choose (m - d) : ℕ) : ℝ) /
        (N.choose m : ℝ) =
      (((n - 1).choose d : ℝ) * (((N - d).choose (m - d) : ℕ) : ℝ) / (N.choose m : ℝ)) *
        ((((N - (n - 1)).choose (m - d) : ℕ) : ℝ) / (((N - d).choose (m - d) : ℕ) : ℝ)) := by
      field_simp
    have hf1 : ((n - 1).choose d : ℝ) * (((N - d).choose (m - d) : ℕ) : ℝ) / (N.choose m : ℝ) ≤
        Real.exp (4 / 10 * Real.log m) := by
      rw [mul_div_assoc]; exact (mul_le_mul_of_nonneg_left hsplit1 (by positivity)).trans hfactor1
    rw [hid, Real.rpow_def_of_pos hm_pos]
    calc
      (((n - 1).choose d : ℝ) * (((N - d).choose (m - d) : ℕ) : ℝ) / (N.choose m : ℝ)) *
          ((((N - (n - 1)).choose (m - d) : ℕ) : ℝ) / (((N - d).choose (m - d) : ℕ) : ℝ))
        ≤ Real.exp (4 / 10 * Real.log m) * Real.exp (-(19 / 10 * Real.log m)) :=
          mul_le_mul hf1 hsplit2' (by positivity) (by positivity)
      _ = Real.exp (Real.log m * -(3 / 2 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  calc
    (#{G ∈ labeledGraphsWithEdges n m | G.degree v = d} : ℝ)
      ≤ ((n - 1).choose d : ℝ) * (((N - (n - 1)).choose (m - d) : ℕ) : ℝ) := hcard_le
    _ ≤ (m : ℝ) ^ (-(3 / 2 : ℝ)) * (N.choose m : ℝ) := (div_le_iff₀ hBM_pos).mp hprod_ratio
    _ = (N.choose m : ℝ) * (m : ℝ) ^ (-(3 / 2 : ℝ)) := mul_comm _ _

/-- For `C = 100` and `GoodThreshold m`, at most `|ℬ_m| / 4` graphs in `ℬ_m` have minimum
degree `< log m / 100`. -/
private lemma card_low_minDegree_le_quarter {m : ℕ} (hgood : GoodThreshold m) :
    let n := ⌊(m : ℝ) / Real.log m⌋₊
    (#{G ∈ labeledGraphsWithEdges n m | (G.minDegree : ℝ) < Real.log m / 100} : ℝ) ≤
      (#(labeledGraphsWithEdges n m) : ℝ) / 4 := by
  intro n
  obtain ⟨hn_ge_100, _, hn_le, _, _, _, _, _⟩ := vertex_and_pair_bounds hgood rfl
  have ⟨hm100, hlog100, _, _⟩ := hgood
  have hm_pos : (0 : ℝ) < m := by positivity
  have hlog_pos : (0 : ℝ) < Real.log m := by linarith only [hlog100]
  set N := n.choose 2
  set D := ⌈Real.log m / 100⌉₊
  have hD_ub : (D : ℝ) ≤ Real.log m / 50 := by
    linarith only [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ Real.log m / 100 by positivity), hlog100]
  have h_nonempty : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hsub : {G ∈ labeledGraphsWithEdges n m | (G.minDegree : ℝ) < Real.log m / 100} ⊆
      Finset.univ.biUnion (fun v : Fin n ↦
        (Finset.range D).biUnion (fun d ↦ {G ∈ labeledGraphsWithEdges n m | G.degree v = d})) := by
    intro G hG
    rcases Finset.mem_filter.mp hG with ⟨hGm, hdeg⟩
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_range, Finset.mem_filter]
    exact ⟨v, G.degree v, hv ▸ Nat.lt_ceil.mpr hdeg, hGm, rfl⟩
  have hnat : #{G ∈ labeledGraphsWithEdges n m | (G.minDegree : ℝ) < Real.log m / 100} ≤
      ∑ v : Fin n, ∑ d ∈ Finset.range D,
        #{G ∈ labeledGraphsWithEdges n m | G.degree v = d} :=
    ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans
      (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le)
  have hcard_union :
      (#{G ∈ labeledGraphsWithEdges n m | (G.minDegree : ℝ) < Real.log m / 100} : ℝ) ≤
        (n : ℝ) * D * ((N.choose m : ℝ) * (m : ℝ) ^ (-(3 / 2 : ℝ))) := by
    calc
      (#{G ∈ labeledGraphsWithEdges n m | (G.minDegree : ℝ) < Real.log m / 100} : ℝ)
        ≤ ∑ v : Fin n, ∑ d ∈ Finset.range D,
            (#{G ∈ labeledGraphsWithEdges n m | G.degree v = d} : ℝ) := by exact_mod_cast hnat
      _ ≤ ∑ _v : Fin n, ∑ _d ∈ Finset.range D,
            ((N.choose m : ℝ) * (m : ℝ) ^ (-(3 / 2 : ℝ))) := by
          gcongr with v _ d hd
          exact card_degree_eq_le_rpow hgood rfl v
            (le_trans (by exact_mod_cast (Finset.mem_range.mp hd).le) hD_ub)
      _ = (n : ℝ) * D * ((N.choose m : ℝ) * (m : ℝ) ^ (-(3 / 2 : ℝ))) := by simp [mul_assoc]
  rw [card_labeledGraphsWithEdges]
  have hnD : (n : ℝ) * D ≤ (m : ℝ) / 50 :=
    (mul_le_mul hn_le hD_ub (by positivity) (by positivity)).trans_eq (by field_simp)
  have hm_rpow : (m : ℝ) * (m : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / 10 := by
    have heq : (m : ℝ) * (m : ℝ) ^ (-(3 / 2 : ℝ)) = ((m : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.rpow_neg hm_pos.le, ← Real.rpow_one_add' hm_pos.le (by norm_num)]; norm_num
    rw [heq, inv_le_comm₀ (by positivity) (by norm_num), show (1 / 10 : ℝ)⁻¹ = 10 by norm_num]
    calc (10 : ℝ) = (100 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [show (100 : ℝ) = (10 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ (m : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hm100) (by norm_num)
  calc
    (#{G ∈ labeledGraphsWithEdges n m | (G.minDegree : ℝ) < Real.log m / 100} : ℝ)
      ≤ ((n : ℝ) * D) * ((N.choose m : ℝ) * (m : ℝ) ^ (-(3 / 2 : ℝ))) := hcard_union
    _ ≤ ((m : ℝ) / 50) * ((N.choose m : ℝ) * (m : ℝ) ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_right hnD (by positivity)
    _ = ((N.choose m : ℝ) / 50) * ((m : ℝ) * (m : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
    _ ≤ ((N.choose m : ℝ) / 50) * (1 / 10) := mul_le_mul_of_nonneg_left hm_rpow (by positivity)
    _ ≤ (N.choose m : ℝ) / 4 := by linarith only [Nat.cast_nonneg (α := ℝ) (N.choose m)]

private lemma card_contains_single_slice_le {m n ℓ : ℕ} (hgood : GoodThreshold m)
    (hn : n = ⌊(m : ℝ) / Real.log m⌋₊) (hℓ : ℓ < m) (hℓ_good : GoodThreshold ℓ)
    (S : Finset (Σ k : ℕ, SimpleGraph (Fin k)))
    (hS_card : (#S : ℝ) ≤ Real.exp ((ℓ : ℝ) * Real.log ℓ - 100 * (ℓ : ℝ) * Real.log (Real.log ℓ)))
    (hS_verts : ∀ H ∈ S, H.1 = ⌊(ℓ : ℝ) / Real.log ℓ⌋₊)
    (hS_edges : ∀ H ∈ S, H.2.edgeSet.ncard = ℓ) :
    (#{G ∈ labeledGraphsWithEdges n m | ∃ H ∈ S, H.2 ⊑ G} : ℝ) ≤
      ((n.choose 2).choose m : ℝ) / (4 * m) := by
  obtain ⟨hn_ge_100, hN_lb, hn_le, _, _, _, _, hm_le_n_ch2⟩ := vertex_and_pair_bounds hgood hn
  rcases hgood with ⟨hm100, hlog100, hllog10, hexp_m14⟩
  rcases hℓ_good with ⟨hℓ100, hlogℓ100, hllogℓ10, _⟩
  have hm_pos : (0 : ℝ) < m := by positivity
  have hlog_pos : (0 : ℝ) < Real.log m := by linarith only [hlog100]
  have hllog_pos : (0 : ℝ) < Real.log (Real.log m) := by linarith only [hllog10]
  have hℓ_pos : (0 : ℝ) < ℓ := by positivity
  have hlogℓ_pos : (0 : ℝ) < Real.log ℓ := by linarith only [hlogℓ100]
  set N := n.choose 2
  have hN_pos : (0 : ℝ) < N := by
    exact_mod_cast (lt_of_lt_of_le (by omega : 0 < m) hm_le_n_ch2)
  have hBM_pos : (0 : ℝ) < (N.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hm_le_n_ch2
  have hpow_H : ∀ H ∈ S, ((n ^ H.1 : ℕ) : ℝ) ≤
      Real.exp ((ℓ : ℝ) * Real.log m / Real.log ℓ) := by
    intro H hH
    have hH1 : (H.1 : ℝ) ≤ (ℓ : ℝ) / Real.log ℓ := by
      rw [hS_verts H hH]; exact Nat.floor_le (by positivity)
    have hn_le_m : (n : ℝ) ≤ m :=
      hn_le.trans (div_le_self hm_pos.le (by linarith only [hlog100]))
    have hn_pos_R : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    calc
      ((n ^ H.1 : ℕ) : ℝ) = (n : ℝ) ^ H.1 := by norm_cast
      _ ≤ (m : ℝ) ^ H.1 := pow_le_pow_left₀ hn_pos_R.le hn_le_m H.1
      _ = Real.exp ((H.1 : ℝ) * Real.log m) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hm_pos, mul_comm]
      _ ≤ Real.exp (((ℓ : ℝ) / Real.log ℓ) * Real.log m) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hH1 hlog_pos.le)
      _ = Real.exp ((ℓ : ℝ) * Real.log m / Real.log ℓ) := by rw [div_mul_eq_mul_div]
  have hm_div_N : (m : ℝ) / N ≤ Real.exp (-Real.log m + 2 + 2 * Real.log (Real.log m)) := by
    have hdiv : (m : ℝ) / N ≤ 3 * (Real.log m) ^ 2 / m := by
      rw [div_le_iff₀ hN_pos]
      have h2 : (m : ℝ) ≤ (3 * (Real.log m) ^ 2 / m) *
          ((48 / 100 : ℝ) * ((m : ℝ) / Real.log m) ^ 2) := by
        have hEq : (3 * (Real.log m) ^ 2 / m) * ((48 / 100 : ℝ) * ((m : ℝ) / Real.log m) ^ 2) =
            (144 / 100 : ℝ) * m := by field_simp; ring
        linarith only [hEq, hm_pos]
      exact h2.trans (mul_le_mul_of_nonneg_left hN_lb (by positivity))
    have h3_eq : (3 : ℝ) * (Real.log m) ^ 2 / m =
        (3 : ℝ) * Real.exp (-Real.log m + 2 * Real.log (Real.log m)) := by
      rw [Real.exp_add, Real.exp_neg, Real.exp_log hm_pos,
        show 2 * Real.log (Real.log m) = Real.log ((Real.log m) ^ 2) by rw [Real.log_pow]; ring,
        Real.exp_log (by positivity)]
      ring
    calc
      (m : ℝ) / N ≤ 3 * (Real.log m) ^ 2 / m := hdiv
      _ = (3 : ℝ) * Real.exp (-Real.log m + 2 * Real.log (Real.log m)) := h3_eq
      _ ≤ Real.exp 2 * Real.exp (-Real.log m + 2 * Real.log (Real.log m)) :=
        mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (2 : ℝ)]) (by positivity)
      _ = Real.exp (-Real.log m + 2 + 2 * Real.log (Real.log m)) := by
        rw [← Real.exp_add]; congr 1; ring
  have hch_ratio : (((N - ℓ).choose (m - ℓ) : ℕ) : ℝ) ≤
      (N.choose m : ℝ) * Real.exp (-(ℓ : ℝ) * Real.log m + 2 * ℓ +
        2 * (ℓ : ℝ) * Real.log (Real.log m)) := by
    have h1 := choose_sub_div_choose_le_pow hℓ.le hm_le_n_ch2
    have h2 : ((m : ℝ) / N) ^ ℓ ≤
        Real.exp (-(ℓ : ℝ) * Real.log m + 2 * ℓ + 2 * (ℓ : ℝ) * Real.log (Real.log m)) :=
      (pow_le_pow_left₀ (by positivity) hm_div_N ℓ).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; ring)
    linarith only [(div_le_iff₀ hBM_pos).mp (h1.trans h2)]
  set E : ℝ := (ℓ : ℝ) * Real.log ℓ - (ℓ : ℝ) * Real.log m -
    100 * (ℓ : ℝ) * Real.log (Real.log ℓ) + 2 * ℓ +
    2 * (ℓ : ℝ) * Real.log (Real.log m) + (ℓ : ℝ) * Real.log m / Real.log ℓ
  have hsum_ub : (#{G ∈ labeledGraphsWithEdges n m | ∃ H ∈ S, H.2 ⊑ G} : ℝ) ≤
      (N.choose m : ℝ) * Real.exp E := by
    set a := (ℓ : ℝ) * Real.log ℓ - 100 * (ℓ : ℝ) * Real.log (Real.log ℓ)
    set b := (ℓ : ℝ) * Real.log m / Real.log ℓ
    set c := -(ℓ : ℝ) * Real.log m + 2 * ℓ + 2 * (ℓ : ℝ) * Real.log (Real.log m)
    calc
      (#{G ∈ labeledGraphsWithEdges n m | ∃ H ∈ S, H.2 ⊑ G} : ℝ)
        ≤ ∑ H ∈ S, ((n ^ H.1 : ℕ) : ℝ) * (((N - ℓ).choose (m - ℓ) : ℕ) : ℝ) := by
          exact_mod_cast card_filter_contains_slice_le (n := n) (m := m) (ℓ := ℓ) S hS_edges hℓ.le
      _ ≤ ∑ _H ∈ S, (Real.exp b * ((N.choose m : ℝ) * Real.exp c)) := by
          gcongr with H hH; exact hpow_H H hH
      _ = (#S : ℝ) * (Real.exp b * ((N.choose m : ℝ) * Real.exp c)) := by simp
      _ ≤ Real.exp a * (Real.exp b * ((N.choose m : ℝ) * Real.exp c)) :=
          mul_le_mul_of_nonneg_right hS_card (by positivity)
      _ = (N.choose m : ℝ) * Real.exp E := by
          have hrearr : Real.exp a * (Real.exp b * ((N.choose m : ℝ) * Real.exp c)) =
              (N.choose m : ℝ) * (Real.exp a * (Real.exp b * Real.exp c)) := by ring
          rw [hrearr, ← Real.exp_add, ← Real.exp_add]; congr 2; dsimp only [E, a, b, c]; ring
  suffices hexp_le : Real.exp E ≤ 1 / (4 * (m : ℝ)) by
    exact (hsum_ub.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))).trans_eq (by ring)
  rcases le_or_gt (ℓ : ℝ) ((m : ℝ) ^ (1 / 4 : ℝ)) with hcase1 | hcase2
  · have hlogℓ_le : Real.log ℓ ≤ Real.log m / 4 :=
      (Real.log_le_log hℓ_pos hcase1).trans_eq (by rw [Real.log_rpow hm_pos]; ring)
    have hll_le_l : 2 + 2 * Real.log (Real.log m) ≤ Real.log m / 4 := by
      have h8 := eight_add_eight_mul_le_exp hllog10
      rw [Real.exp_log hlog_pos] at h8; linarith only [h8]
    have hdiv_logℓ : (ℓ : ℝ) * Real.log m / Real.log ℓ ≤ (ℓ : ℝ) * Real.log m / 100 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hlogℓ100
    have hexp_arg : E ≤ -2 * Real.log m := by
      have h1 := mul_le_mul_of_nonneg_left hlogℓ_le hℓ_pos.le
      have h2 := mul_le_mul_of_nonneg_left hll_le_l hℓ_pos.le
      have h3 : (0 : ℝ) ≤ 100 * (ℓ : ℝ) * Real.log (Real.log ℓ) :=
        mul_nonneg (by positivity) (by linarith only [hllogℓ10])
      have h4 := mul_le_mul_of_nonneg_right (show (100 : ℝ) ≤ ℓ by exact_mod_cast hℓ100) hlog_pos.le
      dsimp only [E]; linarith only [h1, h2, h3, h4, hdiv_logℓ, hlog_pos]
    have h4m_le_m2 : 4 * (m : ℝ) ≤ (m : ℝ) ^ 2 := by
      have hm100R : (100 : ℝ) ≤ m := by exact_mod_cast hm100
      nlinarith only [hm100R]
    calc
      Real.exp E ≤ Real.exp (-2 * Real.log m) := Real.exp_le_exp.mpr hexp_arg
      _ = 1 / (m : ℝ) ^ 2 := by
          rw [show -2 * Real.log m = -(Real.log ((m : ℝ) ^ 2)) by rw [Real.log_pow]; ring,
            Real.exp_neg, Real.exp_log (by positivity), one_div]
      _ ≤ 1 / (4 * (m : ℝ)) := one_div_le_one_div_of_le (by positivity) h4m_le_m2
  · have hlogℓ_le_m : Real.log ℓ ≤ Real.log m :=
      Real.log_le_log hℓ_pos (by exact_mod_cast hℓ.le)
    have hlog_lb : Real.log m / 4 ≤ Real.log ℓ := by
      have h := Real.log_le_log (by positivity) hcase2.le
      rw [Real.log_rpow hm_pos] at h; linarith only [h]
    have hllogℓ_lb : Real.log (Real.log m) - 2 ≤ Real.log (Real.log ℓ) := by
      have hlog4 : Real.log 4 ≤ 2 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
        have he2 : Real.exp 1 ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
        exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by nlinarith only [h2, he2])
      have hlog_div : Real.log (Real.log m / 4) = Real.log (Real.log m) - Real.log 4 :=
        Real.log_div hlog_pos.ne' (by norm_num)
      linarith only [hlog4, hlog_div, Real.log_le_log (by positivity) hlog_lb]
    have hdiv_le_4 : (ℓ : ℝ) * Real.log m / Real.log ℓ ≤ 4 * ℓ := by
      rw [div_le_iff₀ hlogℓ_pos]; nlinarith only [hlog_lb, hℓ_pos]
    have hexp_arg : E ≤ -2 * ((m : ℝ) ^ (1 / 4 : ℝ) * Real.log (Real.log m)) := by
      have h1 := mul_le_mul_of_nonneg_left hlogℓ_le_m hℓ_pos.le
      have h2 := mul_le_mul_of_nonneg_left hllogℓ_lb (show (0 : ℝ) ≤ 100 * (ℓ : ℝ) by positivity)
      have h3 := mul_le_mul_of_nonneg_left hllog10 (show (0 : ℝ) ≤ 48 * (ℓ : ℝ) by positivity)
      have h4 := mul_le_mul_of_nonneg_right hcase2.le hllog_pos.le
      dsimp only [E]; linarith only [h1, h2, h3, h4, hdiv_le_4, hℓ_pos]
    have hexp_4m : 4 * (m : ℝ) ≤
        Real.exp (2 * ((m : ℝ) ^ (1 / 4 : ℝ) * Real.log (Real.log m))) := by
      have hsq_4m : 4 * (m : ℝ) ≤ (2 * (m : ℝ)) ^ 2 := by
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
        nlinarith only [hm1]
      exact (hsq_4m.trans (pow_le_pow_left₀ (by positivity) hexp_m14 2)).trans_eq
        (by rw [← Real.exp_nat_mul]; norm_cast)
    calc
      Real.exp E ≤ Real.exp (-(2 * ((m : ℝ) ^ (1 / 4 : ℝ) * Real.log (Real.log m)))) :=
          Real.exp_le_exp.mpr (by linarith only [hexp_arg])
      _ = 1 / Real.exp (2 * ((m : ℝ) ^ (1 / 4 : ℝ) * Real.log (Real.log m))) := by
          rw [Real.exp_neg, inv_eq_one_div]
      _ ≤ 1 / (4 * (m : ℝ)) := one_div_le_one_div_of_le (by positivity) hexp_4m

/-- For `C = 100` and `GoodThreshold m`, at most `|ℬ_m| / 4` graphs in `ℬ_m` contain a
copy of some graph in `⋃_{M ≤ ℓ < m} S ℓ`. -/
private lemma card_contains_prev_le_quarter {M m : ℕ} (hgood : GoodThreshold m)
    (S : Π ℓ : ℕ, ℓ < m → Finset (Σ k : ℕ, SimpleGraph (Fin k)))
    (hS_good : ∀ ℓ, ℓ < m → M ≤ ℓ → GoodThreshold ℓ)
    (hS_card : ∀ ℓ (hℓ : ℓ < m), M ≤ ℓ →
      (#(S ℓ hℓ) : ℝ) ≤ Real.exp ((ℓ : ℝ) * Real.log ℓ - 100 * (ℓ : ℝ) * Real.log (Real.log ℓ)))
    (hS_verts : ∀ ℓ (hℓ : ℓ < m), M ≤ ℓ → ∀ H ∈ S ℓ hℓ, H.1 = ⌊(ℓ : ℝ) / Real.log ℓ⌋₊)
    (hS_edges : ∀ ℓ (hℓ : ℓ < m), M ≤ ℓ → ∀ H ∈ S ℓ hℓ, H.2.edgeSet.ncard = ℓ) :
    let n := ⌊(m : ℝ) / Real.log m⌋₊
    (#{G ∈ labeledGraphsWithEdges n m |
        ∃ (ℓ : ℕ) (hℓ : ℓ < m), M ≤ ℓ ∧ ∃ H ∈ S ℓ hℓ, H.2 ⊑ G} : ℝ) ≤
      (#(labeledGraphsWithEdges n m) : ℝ) / 4 := by
  intro n
  have hm_pos : (0 : ℝ) < m := by have := hgood.1; positivity
  set N := n.choose 2
  let idxSet := (Finset.univ : Finset (Fin m)).filter (fun i ↦ M ≤ i.1)
  have hsub_all : {G ∈ labeledGraphsWithEdges n m |
        ∃ (ℓ : ℕ) (hℓ : ℓ < m), M ≤ ℓ ∧ ∃ H ∈ S ℓ hℓ, H.2 ⊑ G} ⊆
      idxSet.biUnion (fun i ↦ {G ∈ labeledGraphsWithEdges n m | ∃ H ∈ S i.1 i.2, H.2 ⊑ G}) := by
    intro G hG
    rcases Finset.mem_filter.mp hG with ⟨hGm, ℓ, hℓ, hMℓ, H, hHS, hcont⟩
    simp only [idxSet, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨ℓ, hℓ⟩, hMℓ, hGm, H, hHS, hcont⟩
  have hidx_card : (#idxSet : ℝ) ≤ m := by
    have : #idxSet ≤ m :=
      (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
    exact_mod_cast this
  rw [card_labeledGraphsWithEdges]
  calc
    (#{G ∈ labeledGraphsWithEdges n m |
        ∃ (ℓ : ℕ) (hℓ : ℓ < m), M ≤ ℓ ∧ ∃ H ∈ S ℓ hℓ, H.2 ⊑ G} : ℝ)
      ≤ ∑ i ∈ idxSet,
          (#{G ∈ labeledGraphsWithEdges n m | ∃ H ∈ S i.1 i.2, H.2 ⊑ G} : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub_all).trans Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ idxSet, ((N.choose m : ℝ) / (4 * m)) := by
        gcongr with i hi
        have hMi := (Finset.mem_filter.mp hi).2
        exact card_contains_single_slice_le hgood rfl i.2 (hS_good i.1 i.2 hMi) (S i.1 i.2)
          (hS_card i.1 i.2 hMi) (hS_verts i.1 i.2 hMi) (hS_edges i.1 i.2 hMi)
    _ = (#idxSet : ℝ) * ((N.choose m : ℝ) / (4 * m)) := by simp
    _ ≤ (m : ℝ) * ((N.choose m : ℝ) / (4 * m)) :=
        mul_le_mul_of_nonneg_right hidx_card (by positivity)
    _ = (N.choose m : ℝ) / 4 := by field_simp

/-- Lower bound `(1 / (2 * n!)) * |ℬ_m| ≥ ⌊exp(m log m - 100 m log(log m))⌋₊`. -/
private lemma target_mul_factorial_le_half_card {m : ℕ} (hgood : GoodThreshold m) :
    let n := ⌊(m : ℝ) / Real.log m⌋₊
    let target := ⌊Real.exp ((m : ℝ) * Real.log m - 100 * (m : ℝ) * Real.log (Real.log m))⌋₊
    (target : ℝ) * (n.factorial : ℝ) ≤ (#(labeledGraphsWithEdges n m) : ℝ) / 2 := by
  intro n target
  obtain ⟨hn_ge_100, hN_lb, hn_le, _, _, _, _, hm_le_n_ch2⟩ := vertex_and_pair_bounds hgood rfl
  rcases hgood with ⟨hm100, hlog100, hllog10, _⟩
  have hm_pos : (0 : ℝ) < m := by positivity
  have hlog_pos : (0 : ℝ) < Real.log m := by linarith only [hlog100]
  set N := n.choose 2
  rw [card_labeledGraphsWithEdges]
  have hN_div_m : (m : ℝ) / (3 * (Real.log m) ^ 2) ≤ (N : ℝ) / m := by
    rw [div_le_div_iff₀ (by positivity) hm_pos]
    have hmul : (m : ℝ) * m ≤
        ((48 / 100 : ℝ) * ((m : ℝ) / Real.log m) ^ 2) * (3 * (Real.log m) ^ 2) := by
      have hEq : ((48 / 100 : ℝ) * ((m : ℝ) / Real.log m) ^ 2) * (3 * (Real.log m) ^ 2) =
          (144 / 100 : ℝ) * ((m : ℝ) * m) := by field_simp; ring
      nlinarith only [hEq, hm_pos]
    exact hmul.trans (mul_le_mul_of_nonneg_right hN_lb (by positivity))
  have hch_lb : Real.exp ((m : ℝ) * Real.log m - 2 * (m : ℝ) * Real.log (Real.log m) - 2 * m) ≤
      (N.choose m : ℝ) := by
    have h3_le : (3 : ℝ) ≤ Real.exp 2 := by linarith only [Real.add_one_le_exp (2 : ℝ)]
    have hbase : Real.exp (Real.log m - 2 * Real.log (Real.log m) - 2) ≤
        (m : ℝ) / (3 * (Real.log m) ^ 2) := by
      rw [show Real.exp (Real.log m - 2 * Real.log (Real.log m) - 2) =
          (m : ℝ) / (Real.exp 2 * (Real.log m) ^ 2) by
        rw [sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log hm_pos,
          Real.exp_neg, Real.exp_neg,
          show 2 * Real.log (Real.log m) = Real.log ((Real.log m) ^ 2) by rw [Real.log_pow]; ring,
          Real.exp_log (by positivity)]
        ring]
      gcongr
    calc
      Real.exp ((m : ℝ) * Real.log m - 2 * (m : ℝ) * Real.log (Real.log m) - 2 * m)
        = (Real.exp (Real.log m - 2 * Real.log (Real.log m) - 2)) ^ m := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ ((m : ℝ) / (3 * (Real.log m) ^ 2)) ^ m := pow_le_pow_left₀ (by positivity) hbase m
      _ ≤ ((N : ℝ) / m) ^ m := pow_le_pow_left₀ (by positivity) hN_div_m m
      _ ≤ (N.choose m : ℝ) := div_pow_le_choose hm_le_n_ch2
  have hfact_ub : (n.factorial : ℝ) ≤ Real.exp m := by
    have hn_pos_R : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn_le_m : (n : ℝ) ≤ m :=
      hn_le.trans (div_le_self hm_pos.le (by linarith only [hlog100]))
    calc
      (n.factorial : ℝ) ≤ ((n ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_le_pow n
      _ = (n : ℝ) ^ n := by norm_cast
      _ ≤ (m : ℝ) ^ n := pow_le_pow_left₀ hn_pos_R.le hn_le_m n
      _ = Real.exp ((n : ℝ) * Real.log m) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hm_pos, mul_comm]
      _ ≤ Real.exp m := Real.exp_le_exp.mpr ((le_div_iff₀ hlog_pos).mp hn_le)
  have htarget_ub : (target : ℝ) ≤
      Real.exp ((m : ℝ) * Real.log m - 100 * (m : ℝ) * Real.log (Real.log m)) :=
    Nat.floor_le (by positivity)
  have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
  suffices h2mul : 2 * ((target : ℝ) * (n.factorial : ℝ)) ≤ (N.choose m : ℝ) by
    linarith only [h2mul]
  calc
    2 * ((target : ℝ) * (n.factorial : ℝ))
      ≤ Real.exp 1 * (Real.exp ((m : ℝ) * Real.log m - 100 * (m : ℝ) * Real.log (Real.log m)) *
          Real.exp m) := by gcongr
    _ = Real.exp (1 + ((m : ℝ) * Real.log m - 100 * (m : ℝ) * Real.log (Real.log m)) + m) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp ((m : ℝ) * Real.log m - 2 * (m : ℝ) * Real.log (Real.log m) - 2 * m) := by
        apply Real.exp_le_exp.mpr
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
        nlinarith only [hm1, hllog10]
    _ ≤ (N.choose m : ℝ) := hch_lb

/-- Single recursive step of the antichain construction: given `GoodThreshold m` and previously
constructed slices `S ℓ` for `M ≤ ℓ < m`, constructs a finset `A_m` of pairwise non-isomorphic
graphs on `Fin ⌊m / log m⌋₊` with `m` edges, minimum degree `≥ log m / 100`, avoiding earlier
slices, of exact cardinality `⌊exp(m log m - 100 m log(log m))⌋₊`. -/
private lemma exists_antichain_slice_step {M m : ℕ} (hgood : GoodThreshold m)
    (S : Π ℓ : ℕ, ℓ < m → Finset (Σ k : ℕ, SimpleGraph (Fin k)))
    (hS_good : ∀ ℓ, ℓ < m → M ≤ ℓ → GoodThreshold ℓ)
    (hS_card : ∀ ℓ (hℓ : ℓ < m), M ≤ ℓ →
      (#(S ℓ hℓ) : ℝ) ≤ Real.exp ((ℓ : ℝ) * Real.log ℓ - 100 * (ℓ : ℝ) * Real.log (Real.log ℓ)))
    (hS_verts : ∀ ℓ (hℓ : ℓ < m), M ≤ ℓ → ∀ H ∈ S ℓ hℓ, H.1 = ⌊(ℓ : ℝ) / Real.log ℓ⌋₊)
    (hS_edges : ∀ ℓ (hℓ : ℓ < m), M ≤ ℓ → ∀ H ∈ S ℓ hℓ, H.2.edgeSet.ncard = ℓ) :
    ∃ A : Finset (Σ k : ℕ, SimpleGraph (Fin k)),
      #A = ⌊Real.exp ((m : ℝ) * Real.log m - 100 * (m : ℝ) * Real.log (Real.log m))⌋₊ ∧
      (∀ G ∈ A, G.1 = ⌊(m : ℝ) / Real.log m⌋₊ ∧ G.2.edgeSet.ncard = m ∧
        0 < G.2.minDegree ∧ Real.log m / 100 ≤ (G.2.minDegree : ℝ) ∧
        ∀ (ℓ : ℕ) (hℓ : ℓ < m), M ≤ ℓ → ∀ H ∈ S ℓ hℓ, ¬ (H.2 ⊑ G.2)) ∧
      (∀ G₁ ∈ A, ∀ G₂ ∈ A, G₁ ≠ G₂ → ¬ (G₁.2 ⊑ G₂.2)) := by
  let n := ⌊(m : ℝ) / Real.log m⌋₊
  let target := ⌊Real.exp ((m : ℝ) * Real.log m - 100 * (m : ℝ) * Real.log (Real.log m))⌋₊
  let B := labeledGraphsWithEdges n m
  let bad₁ := {G ∈ B | (G.minDegree : ℝ) < Real.log m / 100}
  let bad₂ := {G ∈ B | ∃ (ℓ : ℕ) (hℓ : ℓ < m), M ≤ ℓ ∧ ∃ H ∈ S ℓ hℓ, H.2 ⊑ G}
  let good := B \ (bad₁ ∪ bad₂)
  have hbad₁ : (#bad₁ : ℝ) ≤ (#B : ℝ) / 4 := card_low_minDegree_le_quarter hgood
  have hbad₂ : (#bad₂ : ℝ) ≤ (#B : ℝ) / 4 :=
    card_contains_prev_le_quarter hgood S hS_good hS_card hS_verts hS_edges
  have htarget : (target : ℝ) * (n.factorial : ℝ) ≤ (#B : ℝ) / 2 :=
    target_mul_factorial_le_half_card hgood
  have hgood_card : target * n.factorial ≤ #good := by
    have hsub_bad : bad₁ ∪ bad₂ ⊆ B :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hbad_union : (#(bad₁ ∪ bad₂) : ℝ) ≤ (#bad₁ : ℝ) + (#bad₂ : ℝ) := by
      exact_mod_cast Finset.card_union_le bad₁ bad₂
    have hsdiff : (#good : ℝ) = (#B : ℝ) - (#(bad₁ ∪ bad₂) : ℝ) := by
      dsimp only [good]
      rw [Finset.card_sdiff_of_subset hsub_bad, Nat.cast_sub (Finset.card_le_card hsub_bad)]
    have hR : ((target * n.factorial : ℕ) : ℝ) ≤ (#good : ℝ) := by
      push_cast; linarith only [hbad₁, hbad₂, htarget, hbad_union, hsdiff]
    exact_mod_cast hR
  obtain ⟨T, hT_sub, hT_card, hT_noniso⟩ := exists_pairwise_noniso_subset good hgood_card
  let lift : SimpleGraph (Fin n) ↪ (Σ k : ℕ, SimpleGraph (Fin k)) :=
    ⟨fun G ↦ ⟨n, G⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2⟩
  refine ⟨T.map lift, by rw [Finset.card_map, hT_card], ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_map.mp hx with ⟨G, hGT, rfl⟩
    have hG_good := hT_sub hGT
    rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hG_good
    rcases hG_good with ⟨hGB, hnot1, hnot2⟩
    have hdeg_ge : Real.log m / 100 ≤ (G.minDegree : ℝ) := by
      by_contra hlt; push Not at hlt; exact hnot1 (Finset.mem_filter.mpr ⟨hGB, hlt⟩)
    have hdeg_pos : 0 < G.minDegree := by
      have hlog_pos : 0 < Real.log m := by linarith only [hgood.2.1]
      exact_mod_cast (lt_of_lt_of_le (by positivity) hdeg_ge : (0 : ℝ) < (G.minDegree : ℝ))
    exact ⟨rfl, mem_labeledGraphsWithEdges_iff.mp hGB, hdeg_pos, hdeg_ge,
      fun ℓ hℓ hMℓ H hHS hcont ↦ hnot2 (Finset.mem_filter.mpr ⟨hGB, ℓ, hℓ, hMℓ, H, hHS, hcont⟩)⟩
  · intro x₁ hx₁ x₂ hx₂ hne hcont
    rcases Finset.mem_map.mp hx₁ with ⟨G₁, hG₁T, rfl⟩
    rcases Finset.mem_map.mp hx₂ with ⟨G₂, hG₂T, rfl⟩
    have hG_ne : G₁ ≠ G₂ := fun h ↦ hne (congrArg lift h)
    have hG₁_edges : G₁.edgeSet.ncard = m :=
      mem_labeledGraphsWithEdges_iff.mp (Finset.mem_sdiff.mp (hT_sub hG₁T)).1
    have hG₂_edges : G₂.edgeSet.ncard = m :=
      mem_labeledGraphsWithEdges_iff.mp (Finset.mem_sdiff.mp (hT_sub hG₂T)).1
    change G₁ ⊑ G₂ at hcont
    rcases SimpleGraph.isContained_iff_exists_le_comap.mp hcont with ⟨f, hf⟩
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, rfl⟩
    rw [← SimpleGraph.map_le_iff_le_comap] at hf
    have hmap_edges : #(G₁.map f).edgeFinset = #G₂.edgeFinset := by
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset, G₁.edgeSet_map f,
        Set.ncard_image_of_injective _ f.sym2Map.injective, hG₁_edges,
        ← ncard_edgeSet_eq_card_edgeFinset, hG₂_edges]
    have hmap_eq : G₁.map f = G₂ := by
      rw [← SimpleGraph.edgeSet_inj, ← SimpleGraph.coe_edgeFinset, ← SimpleGraph.coe_edgeFinset,
        Finset.eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono hf) hmap_edges.ge]
    have hiso : G₁ ≃g G₂ := ⟨Equiv.ofBijective f hf_bij, fun {u v} ↦ by
      rw [← hmap_eq, SimpleGraph.map_adj]
      exact ⟨fun ⟨_, _, hab, ha, hb⟩ ↦ f.injective ha ▸ f.injective hb ▸ hab,
        fun hab ↦ ⟨u, v, hab, rfl, rfl⟩⟩⟩
    exact (hT_noniso G₁ hG₁T G₂ hG₂T hG_ne).false hiso

private lemma ncard_edgeSet_le_of_isContained {n₁ n₂ : ℕ} {G₁ : SimpleGraph (Fin n₁)}
    {G₂ : SimpleGraph (Fin n₂)} (h : G₁ ⊑ G₂) :
    G₁.edgeSet.ncard ≤ G₂.edgeSet.ncard := by
  rcases SimpleGraph.isContained_iff_exists_le_comap.mp h with ⟨f, hf⟩
  rw [← SimpleGraph.map_le_iff_le_comap] at hf
  calc
    G₁.edgeSet.ncard = (G₁.map f).edgeSet.ncard := by
      rw [G₁.edgeSet_map f, Set.ncard_image_of_injective _ f.sym2Map.injective]
    _ ≤ G₂.edgeSet.ncard :=
      Set.ncard_le_ncard (SimpleGraph.edgeSet_subset_edgeSet.mpr hf) G₂.edgeSet.toFinite

end AnalyticStep

/-! ### Main theorems: dense antichain (quantitative and asymptotic) -/

section MainTheorems

open Filter Asymptotics
open scoped Finset

/-- Quantitative dense antichain construction: there exist an antichain `𝒜` of finite simple
graphs, a constant `C > 0`, and a threshold `M : ℕ` such that all edge slices are finite, empty
below `M`, and above `M` have exact floor cardinality `⌊exp(m log m - C m log(log m))⌋₊`, vertex
count `⌊m / log m⌋₊`, and minimum degree at least `(log m) / C > 0`. -/
theorem exists_dense_antichain :
    ∃ (𝒜 : Set (Σ n : ℕ, SimpleGraph (Fin n))) (C : ℝ) (M : ℕ),
      0 < C ∧
      IsGraphAntichain 𝒜 ∧
      (∀ m : ℕ, (edgeSlice 𝒜 m).Finite) ∧
      (∀ m ≥ M,
        (edgeSlice 𝒜 m).ncard =
          ⌊Real.exp ((m : ℝ) * Real.log m - C * (m : ℝ) * Real.log (Real.log m))⌋₊ ∧
        ∀ G ∈ edgeSlice 𝒜 m,
          G.1 = ⌊(m : ℝ) / Real.log m⌋₊ ∧
          0 < G.2.minDegree ∧
          Real.log m / C ≤ (G.2.minDegree : ℝ)) ∧
      (∀ m < M, edgeSlice 𝒜 m = ∅) := by
  classical
  obtain ⟨M, hM_good⟩ := eventually_atTop.mp eventually_goodThreshold
  let step (m : ℕ) (prev : ∀ ℓ : ℕ, ℓ < m → Finset (Σ k : ℕ, SimpleGraph (Fin k))) :
      Finset (Σ k : ℕ, SimpleGraph (Fin k)) :=
    if h : M ≤ m ∧
        (∀ ℓ (hℓ : ℓ < m), M ≤ ℓ →
          (#(prev ℓ hℓ) : ℝ) ≤
            Real.exp ((ℓ : ℝ) * Real.log ℓ - 100 * (ℓ : ℝ) * Real.log (Real.log ℓ))) ∧
        (∀ ℓ (hℓ : ℓ < m), M ≤ ℓ → ∀ H ∈ prev ℓ hℓ, H.1 = ⌊(ℓ : ℝ) / Real.log ℓ⌋₊) ∧
        (∀ ℓ (hℓ : ℓ < m), M ≤ ℓ → ∀ H ∈ prev ℓ hℓ, H.2.edgeSet.ncard = ℓ) then
      Classical.choose (exists_antichain_slice_step (hM_good m h.1) prev
        (fun ℓ _ hMℓ ↦ hM_good ℓ hMℓ) h.2.1 h.2.2.1 h.2.2.2)
    else ∅
  let slices : ℕ → Finset (Σ k : ℕ, SimpleGraph (Fin k)) := Nat.lt_wfRel.wf.fix step
  have hslices : ∀ m : ℕ,
      (M ≤ m →
        #(slices m) =
          ⌊Real.exp ((m : ℝ) * Real.log m - 100 * (m : ℝ) * Real.log (Real.log m))⌋₊ ∧
        (∀ G ∈ slices m, G.1 = ⌊(m : ℝ) / Real.log m⌋₊ ∧ G.2.edgeSet.ncard = m ∧
          0 < G.2.minDegree ∧ Real.log m / 100 ≤ (G.2.minDegree : ℝ) ∧
          ∀ ℓ < m, M ≤ ℓ → ∀ H ∈ slices ℓ, ¬ (H.2 ⊑ G.2)) ∧
        (∀ G₁ ∈ slices m, ∀ G₂ ∈ slices m, G₁ ≠ G₂ → ¬ (G₁.2 ⊑ G₂.2))) ∧
      (m < M → slices m = ∅) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      have hfix : slices m = step m (fun ℓ _ ↦ slices ℓ) := WellFounded.fix_eq _ step m
      constructor
      · intro hMm
        have hcond : M ≤ m ∧
            (∀ ℓ < m, M ≤ ℓ →
              (#(slices ℓ) : ℝ) ≤
                Real.exp ((ℓ : ℝ) * Real.log ℓ - 100 * (ℓ : ℝ) * Real.log (Real.log ℓ))) ∧
            (∀ ℓ < m, M ≤ ℓ → ∀ H ∈ slices ℓ, H.1 = ⌊(ℓ : ℝ) / Real.log ℓ⌋₊) ∧
            (∀ ℓ < m, M ≤ ℓ → ∀ H ∈ slices ℓ, H.2.edgeSet.ncard = ℓ) :=
          ⟨hMm, fun ℓ hℓ hMℓ ↦ by rw [((ih ℓ hℓ).1 hMℓ).1]; exact Nat.floor_le (by positivity),
            fun ℓ hℓ hMℓ H hH ↦ ((ih ℓ hℓ).1 hMℓ).2.1 H hH |>.1,
            fun ℓ hℓ hMℓ H hH ↦ ((ih ℓ hℓ).1 hMℓ).2.1 H hH |>.2.1⟩
        have hspec := Classical.choose_spec (exists_antichain_slice_step (hM_good m hMm)
          (fun ℓ _ ↦ slices ℓ) (fun ℓ _ hMℓ ↦ hM_good ℓ hMℓ) hcond.2.1 hcond.2.2.1 hcond.2.2.2)
        have heq : slices m = Classical.choose (exists_antichain_slice_step (hM_good m hMm)
            (fun ℓ _ ↦ slices ℓ) (fun ℓ _ hMℓ ↦ hM_good ℓ hMℓ)
            hcond.2.1 hcond.2.2.1 hcond.2.2.2) := by
          rw [hfix]; dsimp only [step]; rw [dite_eq_left hcond]
        exact heq ▸ hspec
      · intro hlt
        rw [hfix]; dsimp only [step]; exact dite_eq_right (fun h ↦ absurd h.1 (not_le.mpr hlt))
  have hge_of_mem : ∀ {k} {G}, G ∈ slices k → M ≤ k := fun {k G} hGk ↦ by
    by_contra hlt; push Not at hlt; rw [(hslices k).2 hlt] at hGk; exact Finset.notMem_empty G hGk
  let 𝒜 : Set (Σ n : ℕ, SimpleGraph (Fin n)) := ⋃ m : ℕ, (slices m : Set _)
  have hslice_eq : ∀ m : ℕ, edgeSlice 𝒜 m = (slices m : Set _) := fun m ↦ by
    ext G
    simp only [mem_edgeSlice_iff, Set.mem_iUnion, Finset.mem_coe, 𝒜]
    refine ⟨fun ⟨⟨ℓ, hGℓ⟩, hcard⟩ ↦ ?_,
      fun hGm ↦ ⟨⟨m, hGm⟩, (((hslices m).1 (hge_of_mem hGm)).2.1 G hGm).2.1⟩⟩
    have hℓm : ℓ = m := (((hslices ℓ).1 (hge_of_mem hGℓ)).2.1 G hGℓ).2.1.symm.trans hcard
    rwa [← hℓm]
  refine ⟨𝒜, 100, M, by norm_num, ?_, fun m ↦ by rw [hslice_eq m]; exact (slices m).finite_toSet,
    fun m hm ↦ ?_, fun m hm ↦ by rw [hslice_eq m, (hslices m).2 hm, Finset.coe_empty]⟩
  · intro G hG H hH hne hcont
    simp only [Set.mem_iUnion, Finset.mem_coe, 𝒜] at hG hH
    rcases hG with ⟨ℓ, hGℓ⟩; rcases hH with ⟨m, hHm⟩
    have hMℓ := hge_of_mem hGℓ; have hMm := hge_of_mem hHm
    have hℓ_le_m : ℓ ≤ m := by
      have h1 := (((hslices ℓ).1 hMℓ).2.1 G hGℓ).2.1
      have h2 := (((hslices m).1 hMm).2.1 H hHm).2.1
      simpa [h1, h2] using ncard_edgeSet_le_of_isContained hcont
    rcases lt_or_eq_of_le hℓ_le_m with hlt | rfl
    · exact (((hslices m).1 hMm).2.1 H hHm).2.2.2.2 ℓ hlt hMℓ G hGℓ hcont
    · exact ((hslices ℓ).1 hMℓ).2.2 G hGℓ H hHm hne hcont
  · rw [hslice_eq m, Set.ncard_coe_finset]
    refine ⟨((hslices m).1 hm).1, fun G hG ↦ ?_⟩
    have hspec := ((hslices m).1 hm).2.1 G hG
    exact ⟨hspec.1, hspec.2.2.1, hspec.2.2.2.1⟩

/-- Asymptotic formulation of the dense graph antichain construction: there exists an antichain
`𝒜` of finite simple graphs with finite `m`-edge slices `𝒜_m` such that
`|𝒜_m| = exp(m log m + O(m log log m))`, every `G ∈ 𝒜_m` has `|G| = m / log m + O(1)`, and every
`G ∈ 𝒜_m` has positive minimum degree `Ω(log m)`. -/
theorem exists_antichain_asymptotic :
    ∃ (𝒜 : Set (Σ n : ℕ, SimpleGraph (Fin n))),
      IsGraphAntichain 𝒜 ∧
      (∀ m : ℕ, (edgeSlice 𝒜 m).Finite) ∧
      (∃ f : ℕ → ℝ,
        f =O[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) * Real.log (Real.log m)) ∧
        ∀ᶠ m : ℕ in Filter.atTop,
          ((edgeSlice 𝒜 m).ncard : ℝ) = Real.exp ((m : ℝ) * Real.log m + f m)) ∧
      (∃ C₁ : ℝ, ∀ m : ℕ, ∀ G ∈ edgeSlice 𝒜 m,
        |(G.1 : ℝ) - (m : ℝ) / Real.log m| ≤ C₁) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, ∀ G ∈ edgeSlice 𝒜 m,
        0 < G.2.minDegree ∧ c * Real.log m ≤ (G.2.minDegree : ℝ)) := by
  obtain ⟨𝒜, C, M, hC, h𝒜, hfin, hge, hlt⟩ := exists_dense_antichain
  let f : ℕ → ℝ := fun m ↦ Real.log ((edgeSlice 𝒜 m).ncard : ℝ) - (m : ℝ) * Real.log m
  have hlog : Tendsto (fun m : ℕ ↦ Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hllog : Tendsto (fun m : ℕ ↦ Real.log (Real.log (m : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hev : ∀ᶠ m : ℕ in atTop,
      M ≤ m ∧ 2 ≤ m ∧ 1 ≤ Real.log (Real.log m) ∧
      2 ≤ Real.exp ((m : ℝ) * Real.log m - C * (m : ℝ) * Real.log (Real.log m)) := by
    have h_o : (fun x : ℝ ↦ Real.log x) =o[atTop] (fun x : ℝ ↦ x ^ (1 : ℝ)) :=
      isLittleO_log_rpow_atTop (by norm_num)
    have h_ev := hlog.eventually (h_o.bound (show (0 : ℝ) < 1 / (2 * C) by positivity))
    filter_upwards [eventually_ge_atTop M, eventually_ge_atTop 2, hlog.eventually_ge_atTop 2,
      hllog.eventually_ge_atTop 1, h_ev] with m hmM hm2 hlog2 hllog1 hratio
    have hnorm : Real.log (Real.log m) ≤ (1 / (2 * C)) * Real.log m := by
      simpa [Real.norm_eq_abs, Real.rpow_one,
        abs_of_nonneg (by linarith only [hllog1] : (0 : ℝ) ≤ Real.log (Real.log m)),
        abs_of_nonneg (by linarith only [hlog2] : (0 : ℝ) ≤ Real.log m)] using hratio
    have hCll : C * Real.log (Real.log m) ≤ Real.log m / 2 :=
      (mul_le_mul_of_nonneg_left hnorm hC.le).trans_eq (by field_simp)
    have hm2R : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    have harg : (1 : ℝ) ≤ (m : ℝ) * Real.log m - C * (m : ℝ) * Real.log (Real.log m) := by
      have h1 := mul_le_mul_of_nonneg_left hCll (show (0 : ℝ) ≤ m by linarith only [hm2R])
      nlinarith only [h1, hm2R, hlog2]
    exact ⟨hmM, hm2, hllog1, Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr harg)⟩
  refine ⟨𝒜, h𝒜, hfin, ⟨f, ?_, ?_⟩, ⟨1, ?_⟩, ⟨1 / C, by positivity, ?_⟩⟩
  · refine IsBigO.of_bound (C + 1) ?_
    filter_upwards [hev] with m ⟨hmM, hm2, hllog1, hexp2⟩
    set x := Real.exp ((m : ℝ) * Real.log m - C * (m : ℝ) * Real.log (Real.log m))
    have hcard : ((edgeSlice 𝒜 m).ncard : ℝ) = (⌊x⌋₊ : ℝ) := by rw [(hge m hmM).1]
    have hfl_lb : x / 2 ≤ (⌊x⌋₊ : ℝ) := by linarith only [Nat.sub_one_lt_floor x, hexp2]
    have hlog_ub : Real.log ((edgeSlice 𝒜 m).ncard : ℝ) ≤ Real.log x := by
      rw [hcard]
      exact Real.log_le_log (by linarith only [hfl_lb, hexp2])
        (Nat.floor_le (by linarith only [hexp2]))
    have hlog_lb : Real.log x - Real.log 2 ≤ Real.log ((edgeSlice 𝒜 m).ncard : ℝ) := by
      rw [hcard, ← Real.log_div (by linarith only [hexp2]) (by norm_num)]
      exact Real.log_le_log (by linarith only [hexp2]) hfl_lb
    have hlog2 : Real.log 2 ≤ 1 :=
      (Real.log_le_iff_le_exp (by norm_num)).mpr Real.exp_one_gt_two.le
    have hlogx : Real.log x = (m : ℝ) * Real.log m - C * (m : ℝ) * Real.log (Real.log m) :=
      Real.log_exp _
    have hmll_ge : (1 : ℝ) ≤ (m : ℝ) * Real.log (Real.log m) := by
      have hm2R : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      nlinarith only [hm2R, hllog1]
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by linarith only [hmll_ge] : (0 : ℝ) ≤ (m : ℝ) * Real.log (Real.log m)),
      abs_le]
    dsimp only [f]
    constructor <;> nlinarith only [hlog_lb, hlog_ub, hlogx, hlog2, hmll_ge, hC]
  · filter_upwards [hev] with m ⟨hmM, _, _, hexp2⟩
    set x := Real.exp ((m : ℝ) * Real.log m - C * (m : ℝ) * Real.log (Real.log m))
    have hcard_pos : (0 : ℝ) < ((edgeSlice 𝒜 m).ncard : ℝ) := by
      rw [(hge m hmM).1]; linarith only [Nat.sub_one_lt_floor x, hexp2]
    dsimp only [f]
    rw [add_sub_cancel, Real.exp_log hcard_pos]
  · intro m G hG
    rcases lt_or_ge m M with hm | hm
    · rw [hlt m hm] at hG; exact hG.elim
    · have hG1 : (G.1 : ℝ) = (⌊(m : ℝ) / Real.log m⌋₊ : ℝ) := by rw [((hge m hm).2 G hG).1]
      rw [hG1, abs_le]
      exact ⟨by linarith only [Nat.sub_one_lt_floor ((m : ℝ) / Real.log m)], by
        linarith only [Nat.floor_le (div_nonneg (Nat.cast_nonneg m) (Real.log_natCast_nonneg m))]⟩
  · intro m G hG
    rcases lt_or_ge m M with hm | hm
    · rw [hlt m hm] at hG; exact hG.elim
    · have hspec := (hge m hm).2 G hG
      exact ⟨hspec.2.1, by rw [one_div_mul_eq_div]; exact hspec.2.2⟩

end MainTheorems

end Papers.arxiv_2401_10847
