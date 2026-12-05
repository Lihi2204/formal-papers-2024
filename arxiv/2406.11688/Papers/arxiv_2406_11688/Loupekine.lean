module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atílio Gomes Luiz, Francisco Anderson Silva
   Vieira, "Independent [k]-Roman Domination on Graphs", arXiv:2406.11688 (v1),
   https://arxiv.org/abs/2406.11688v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_11688.Bounds
public import Papers.arxiv_2406_11688.LoupekineConstruction

/-!
# Independent `[k]`-Roman Domination on Loupekine Snarks

Formalization of the upper and lower domination bounds in Section 5 of
Atílio G. Luiz and Francisco Anderson Silva Vieira, *Independent `[k]`-Roman Domination on Graphs*
(`arXiv:2406.11688v1`), proved under standard Lean axioms on the canonical Loupekine $LP_1$- and
$LP_0$-snark graphs from `LoupekineConstruction`:

1. **General $\ell$-$LP_1$-snark upper bound**: explicit `[k]`-IRDF `lp1UpperFn` establishing
   $i_{[kR]}(G_L) \le 2(k + 1)\ell + k\sigma$.
2. **Improved $\ell$-$LP_0$-snark upper bounds via double and triple gadgets**: explicit `[k]`-IRDF
   `lp0IndepUpperFn` establishing $i_{[kR]}(G_L) \le 2(k + 1)\ell + (k - 1)\sigma$ for $1 \le k$,
   and explicit `[k]`-RDF `lp0RomanUpperFn` establishing $\gamma_{[kR]}(G_L) \le 2(k + 1)\ell$.
3. **Domination and independent `[k]`-Roman lower bounds on $\ell$-$LP_0$-snarks**: proof under
   standard Lean axioms of Pereira's domination lower bound
   $\gamma(G_L) \ge \lfloor (7\ell + \sigma)/4 \rfloor + 1$ via closed-neighborhood `1`-perfect
   code exclusion modulo `3` across consecutive blocks, followed by the improved lower bound
   $i_{[kR]}(G_L) \ge \lceil (k + 1)(7\ell + \sigma)/4 \rceil + 1$ for $4 \le k$.

## Main declarations

- **$\ell$-$LP_1$-snark upper bound**: `lp1UpperFn`, `isIndepKRomanDomFn_lp1UpperFn`,
  `kRomanWeight_lp1UpperFn`, `indepKRomanDomNum_loupekineLP1_le`.
- **$\ell$-$LP_0$-snark gadget `[k]`-IRDF & `[k]`-RDF upper bounds**:
  `LoupekineLP1.tripleBlocks0`, `LoupekineLP1.tripleBlocks1`, `LoupekineLP1.tripleBlocks2`,
  `lp0IndepUpperFn`, `isIndepKRomanDomFn_lp0IndepUpperFn`, `kRomanWeight_lp0IndepUpperFn`,
  `indepKRomanDomNum_loupekineLP0_le`, `lp0RomanUpperFn`, `isKRomanDomFn_lp0RomanUpperFn`,
  `kRomanWeight_lp0RomanUpperFn`, `kRomanDomNum_loupekineLP0_le`.
- **$\ell$-$LP_0$-snark lower bounds**: `dominationNumber_loupekineLP0_ge`,
  `div_add_one_le_indepKRomanDomNum_loupekineLP0`,
  `lower_bound_indepKRomanDomNum_loupekineLP0`.

## Source correspondence

- `main.tex`, Section 5:
  - Theorem 23 (`\label{thm:upperGammaDRLP1}`, lines 1853–1870) and Figure 16: `lp1UpperFn`,
    `isIndepKRomanDomFn_lp1UpperFn`,
    `kRomanWeight_lp1UpperFn`, `indepKRomanDomNum_loupekineLP1_le`.
  - Theorem 24 (`\label{thm:upperBoundLP0iDR}`, lines 2028–2039) and Figure 18:
    `lp0IndepUpperFn`, `isIndepKRomanDomFn_lp0IndepUpperFn`,
    `kRomanWeight_lp0IndepUpperFn`, `indepKRomanDomNum_loupekineLP0_le`.
  - Theorem 25 (`\label{thm:upperBoundLP0gammaDR}`, lines 2176–2185) and Figure 19:
    `lp0RomanUpperFn`, `isKRomanDomFn_lp0RomanUpperFn`,
    `kRomanWeight_lp0RomanUpperFn`, `kRomanDomNum_loupekineLP0_le`.
  - Theorem 26 (`\label{thm:PereiraLowerBoundGammaLP0}`, lines 2266–2269; Pereira 2020):
    `dominationNumber_loupekineLP0_ge`.
  - Theorem 27 (`\label{thm:lowerBoundLP0}`, lines 2271–2292):
    `div_add_one_le_indepKRomanDomNum_loupekineLP0`,
    `lower_bound_indepKRomanDomNum_loupekineLP0`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_11688

open SimpleGraph

/-! ### 1. Shared `[k]`-RDF Criterion and Upper Bound on $\ell$-$LP_1$-Snarks -/

section LP1UpperBound

private lemma isKRomanDomFn_of_forall_lt_exists_adj_succ {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} {f : V → ℕ} (hle : ∀ v : V, f v ≤ k + 1)
    (hdom : ∀ v : V, f v < k → ∃ w : V, G.Adj v w ∧ f w = k + 1) :
    G.IsKRomanDomFn k f := by
  classical
  refine isKRomanDomFn_iff_activeNeighborFinset.mpr ⟨hle, fun v hv ↦ ?_⟩
  obtain ⟨w, hadj, hfw⟩ := hdom v hv
  have hw : w ∈ G.activeNeighborFinset f v := mem_activeNeighborFinset.mpr ⟨hadj, by omega⟩
  rw [← Finset.add_sum_erase _ _ hw, hfw]
  have herase : ((G.activeNeighborFinset f v).erase w).card ≤
      ∑ u ∈ (G.activeNeighborFinset f v).erase w, f u := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun u hu ↦
      (mem_activeNeighborFinset.mp (Finset.mem_of_mem_erase hu)).2
  have hcard := Finset.card_erase_add_one hw
  omega

private lemma sum_fin7_pq (c : ℕ) :
    (∑ x : Fin 7, if x = lpP ∨ x = lpQ then c else 0) = 2 * c := by
  simp only [Fin.sum_univ_seven]
  change c + c + 0 + 0 + 0 + 0 + 0 = 2 * c
  omega

private lemma sum_fin7_sv (c : ℕ) :
    (∑ x : Fin 7, if x = lpS ∨ x = lpV then c else 0) = 2 * c := by
  simp only [Fin.sum_univ_seven]
  change 0 + 0 + 0 + c + 0 + 0 + c = 2 * c
  omega

private lemma sum_fin7_ru (c : ℕ) :
    (∑ x : Fin 7, if x = lpR ∨ x = lpU then c else 0) = 2 * c := by
  simp only [Fin.sum_univ_seven]
  change 0 + 0 + c + 0 + 0 + c + 0 = 2 * c
  omega

private lemma sum_fin7_t (c : ℕ) :
    (∑ x : Fin 7, if x = lpT then c else 0) = c := by
  simp only [Fin.sum_univ_seven]
  change 0 + 0 + 0 + 0 + c + 0 + 0 = c
  omega

private lemma plugStep_endpoints {ℓ σ : ℕ} {L : LoupekineLP1 ℓ σ} {i : Fin ℓ} {a b : Fin 7}
    (h : L.plugStep i a b) : (a = lpS ∨ a = lpV) ∧ (b = lpR ∨ b = lpU) := by
  rw [LoupekineLP1.plugStep_def] at h
  split_ifs at h <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private lemma not_loupekineBlock_adj_pq {a b : Fin 7} (ha : a = lpP ∨ a = lpQ)
    (hb : b = lpP ∨ b = lpQ) : ¬ loupekineBlock.Adj a b := by
  revert a b ha hb; decide

private lemma not_loupekineBlock_adj_sv {a b : Fin 7} (ha : a = lpS ∨ a = lpV)
    (hb : b = lpS ∨ b = lpV) : ¬ loupekineBlock.Adj a b := by
  revert a b ha hb; decide

private lemma not_loupekineBlock_adj_ru {a b : Fin 7} (ha : a = lpR ∨ a = lpU)
    (hb : b = lpR ∨ b = lpU) : ¬ loupekineBlock.Adj a b := by
  revert a b ha hb; decide

variable {ℓ σ : ℕ}

/-- Explicit `[k]`-IRDF labeling on an $\ell$-$LP_1$-snark `L` assigning `k + 1` to internal
vertices $p_i, q_i$ of every block $B_i$, `0` to all border vertices $r_i, s_i, t_i, u_i, v_i$,
and `k` to every link-vertex $z_m$. -/
def lp1UpperFn (_L : LoupekineLP1 ℓ σ) (k : ℕ) : LoupekineVert ℓ σ → ℕ
  | Sum.inl (_, b) => if b = lpP ∨ b = lpQ then k + 1 else 0
  | Sum.inr _ => k

@[simp] lemma lp1UpperFn_inl (L : LoupekineLP1 ℓ σ) (k : ℕ) (i : Fin ℓ) (b : Fin 7) :
    lp1UpperFn L k (Sum.inl (i, b)) = if b = lpP ∨ b = lpQ then k + 1 else 0 := rfl

@[simp] lemma lp1UpperFn_inr (L : LoupekineLP1 ℓ σ) (k : ℕ) (m : Fin σ) :
    lp1UpperFn L k (Sum.inr m) = k := rfl

/-- For every `L : LoupekineLP1 ℓ σ` and `k : ℕ`, `lp1UpperFn L k` is a `[k]`-IRDF of `L.graph`. -/
theorem isIndepKRomanDomFn_lp1UpperFn (L : LoupekineLP1 ℓ σ) (k : ℕ) :
    IsIndepKRomanDomFn L.graph k (lp1UpperFn L k) := by
  refine ⟨isKRomanDomFn_of_forall_lt_exists_adj_succ (fun v ↦ ?_) (fun v hv ↦ ?_),
    fun u hu w hw _ hadj ↦ ?_⟩
  · rcases v with ⟨_, b⟩ | _
    · simp only [lp1UpperFn_inl]; split_ifs <;> omega
    · simp only [lp1UpperFn_inr]; omega
  · rcases v with ⟨i, b⟩ | m
    · simp only [lp1UpperFn_inl] at hv
      fin_cases b
      · simp at hv
      · simp at hv
      · exact ⟨Sum.inl (i, lpQ), Or.inl ⟨rfl, by decide⟩, by simp⟩
      · exact ⟨Sum.inl (i, lpP), Or.inl ⟨rfl, by decide⟩, by simp⟩
      · exact ⟨Sum.inl (i, lpP), Or.inl ⟨rfl, by decide⟩, by simp⟩
      · exact ⟨Sum.inl (i, lpP), Or.inl ⟨rfl, by decide⟩, by simp⟩
      · exact ⟨Sum.inl (i, lpQ), Or.inl ⟨rfl, by decide⟩, by simp⟩
    · simp at hv
  · rcases u with ⟨i, a⟩ | m₁ <;> rcases w with ⟨j, b⟩ | m₂
    · simp only [mem_activeSet, lp1UpperFn_inl] at hu hw
      have ha : a = lpP ∨ a = lpQ := by by_contra h; simp [h] at hu
      have hb : b = lpP ∨ b = lpQ := by by_contra h; simp [h] at hw
      rcases hadj with ⟨rfl, hab⟩ | ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨haT, -⟩
      · exact not_loupekineBlock_adj_pq ha hb hab
      · rcases ha with rfl | rfl <;> rcases (plugStep_endpoints hp).1 with h | h <;>
          exact absurd h (by decide)
      · rcases hb with rfl | rfl <;> rcases (plugStep_endpoints hp).1 with h | h <;>
          exact absurd h (by decide)
      · rcases ha with rfl | rfl <;> exact absurd haT (by decide)
    · simp only [LoupekineLP1.graph_adj_inl_inr] at hadj
      rcases hadj with ⟨rfl, -⟩; simp [show lpT ≠ lpP by decide, show lpT ≠ lpQ by decide] at hu
    · simp only [LoupekineLP1.graph_adj_inr_inl] at hadj
      rcases hadj with ⟨rfl, -⟩; simp [show lpT ≠ lpP by decide, show lpT ≠ lpQ by decide] at hw
    · exact hadj

/-- Total weight of `lp1UpperFn L k`: $\omega(f) = 2(k + 1)\ell + k\sigma$. -/
@[simp] theorem kRomanWeight_lp1UpperFn (L : LoupekineLP1 ℓ σ) (k : ℕ) :
    kRomanWeight (lp1UpperFn L k) = 2 * (k + 1) * ℓ + k * σ := by
  rw [kRomanWeight_def, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [lp1UpperFn_inl, lp1UpperFn_inr, sum_fin7_pq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  ring

/-- Upper bound $i_{[kR]}(G_L) \le 2(k + 1)\ell + k\sigma$ on every $\ell$-$LP_1$-snark `L` and
every `k : ℕ`. -/
theorem indepKRomanDomNum_loupekineLP1_le (L : LoupekineLP1 ℓ σ) (k : ℕ) :
    indepKRomanDomNum L.graph k ≤ 2 * (k + 1) * ℓ + k * σ :=
  (indepKRomanDomNum_le_of_isIndepKRomanDomFn (isIndepKRomanDomFn_lp1UpperFn L k)).trans_eq
    (kRomanWeight_lp1UpperFn L k)

end LP1UpperBound

/-! ### 2. Gadget Labelings and Improved Upper Bounds on $\ell$-$LP_0$-Snarks -/

section LP0UpperBounds

variable {ℓ σ : ℕ}

/-- First blocks `i_m = L.tripleStart hL m` of all triple gadgets of an $\ell$-$LP_0$-snark `L`. -/
noncomputable def LoupekineLP1.tripleBlocks0 {L : LoupekineLP1 ℓ σ} (hL : L.IsLP0) :
    Finset (Fin ℓ) :=
  Finset.univ.image (L.tripleStart hL)

/-- Middle blocks `cycSucc (L.tripleStart hL m)` of all triple gadgets of an $\ell$-$LP_0$-snark
`L`. -/
noncomputable def LoupekineLP1.tripleBlocks1 {L : LoupekineLP1 ℓ σ} (hL : L.IsLP0) :
    Finset (Fin ℓ) :=
  Finset.univ.image fun m ↦ cycSucc (L.tripleStart hL m)

/-- Final blocks `cycSucc (cycSucc (L.tripleStart hL m))` of all triple gadgets of an
$\ell$-$LP_0$-snark `L`. -/
noncomputable def LoupekineLP1.tripleBlocks2 {L : LoupekineLP1 ℓ σ} (hL : L.IsLP0) :
    Finset (Fin ℓ) :=
  Finset.univ.image fun m ↦ cycSucc (cycSucc (L.tripleStart hL m))

private lemma card_tripleBlocks1 {L : LoupekineLP1 ℓ σ} (hL : L.IsLP0) :
    (L.tripleBlocks1 hL).card = σ := by
  rw [LoupekineLP1.tripleBlocks1, Finset.card_image_of_injective _
    (fun m₁ m₂ h ↦ L.tripleStart_injective hL (cycSucc_injective h)),
    Finset.card_univ, Fintype.card_fin]

private lemma eq_of_mem_linkTriples_both {L : LoupekineLP1 ℓ σ} {m₁ m₂ : Fin σ} (b : Fin ℓ)
    (h₁ : b ∈ L.linkTriples m₁) (h₂ : b ∈ L.linkTriples m₂) : m₁ = m₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp (L.pairwiseDisjoint_linkTriples hne) h₁ h₂

private lemma disjoint_tripleBlocks01 {L : LoupekineLP1 ℓ σ} (hL : L.IsLP0) :
    Disjoint (L.tripleBlocks0 hL) (L.tripleBlocks1 hL) := by
  have hℓ2 : 2 ≤ ℓ := by have := L.three_le; omega
  refine Finset.disjoint_left.mpr fun b hb0 hb1 ↦ ?_
  simp only [LoupekineLP1.tripleBlocks0, LoupekineLP1.tripleBlocks1, Finset.mem_image,
    Finset.mem_univ, true_and] at hb0 hb1
  obtain ⟨m₀, rfl⟩ := hb0; obtain ⟨m₁, hEq⟩ := hb1
  have hm : m₀ = m₁ := eq_of_mem_linkTriples_both (L.tripleStart hL m₀)
    (by rw [L.linkTriples_eq_tripleStart hL m₀]; simp)
    (by rw [← hEq, L.linkTriples_eq_tripleStart hL m₁]; simp)
  subst hm
  exact cycSucc_ne_self hℓ2 (L.tripleStart hL m₀) hEq

private lemma disjoint_tripleBlocks02 {L : LoupekineLP1 ℓ σ} (hL : L.IsLP0) :
    Disjoint (L.tripleBlocks0 hL) (L.tripleBlocks2 hL) := by
  refine Finset.disjoint_left.mpr fun b hb0 hb2 ↦ ?_
  simp only [LoupekineLP1.tripleBlocks0, LoupekineLP1.tripleBlocks2, Finset.mem_image,
    Finset.mem_univ, true_and] at hb0 hb2
  obtain ⟨m₀, rfl⟩ := hb0; obtain ⟨m₂, hEq⟩ := hb2
  have hm : m₀ = m₂ := eq_of_mem_linkTriples_both (L.tripleStart hL m₀)
    (by rw [L.linkTriples_eq_tripleStart hL m₀]; simp)
    (by rw [← hEq, L.linkTriples_eq_tripleStart hL m₂]; simp)
  subst hm
  exact cycSucc_cycSucc_ne_self L.three_le (L.tripleStart hL m₀) hEq

private lemma disjoint_tripleBlocks12 {L : LoupekineLP1 ℓ σ} (hL : L.IsLP0) :
    Disjoint (L.tripleBlocks1 hL) (L.tripleBlocks2 hL) := by
  have hℓ2 : 2 ≤ ℓ := by have := L.three_le; omega
  refine Finset.disjoint_left.mpr fun b hb1 hb2 ↦ ?_
  simp only [LoupekineLP1.tripleBlocks1, LoupekineLP1.tripleBlocks2, Finset.mem_image,
    Finset.mem_univ, true_and] at hb1 hb2
  obtain ⟨m₁, rfl⟩ := hb1; obtain ⟨m₂, hEq⟩ := hb2
  have hm : m₁ = m₂ := eq_of_mem_linkTriples_both (cycSucc (L.tripleStart hL m₁))
    (by rw [L.linkTriples_eq_tripleStart hL m₁]; simp)
    (by rw [← hEq, L.linkTriples_eq_tripleStart hL m₂]; simp)
  subst hm
  exact cycSucc_ne_self hℓ2 (cycSucc (L.tripleStart hL m₁)) hEq

private lemma cycSucc_mem_tripleBlocks1_iff {L : LoupekineLP1 ℓ σ} (hL : L.IsLP0) (b : Fin ℓ) :
    cycSucc b ∈ L.tripleBlocks1 hL ↔ b ∈ L.tripleBlocks0 hL := by
  simp only [LoupekineLP1.tripleBlocks1, LoupekineLP1.tripleBlocks0, Finset.mem_image,
    Finset.mem_univ, true_and, cycSucc_injective.eq_iff]

private lemma cycSucc_mem_tripleBlocks2_iff {L : LoupekineLP1 ℓ σ} (hL : L.IsLP0) (b : Fin ℓ) :
    cycSucc b ∈ L.tripleBlocks2 hL ↔ b ∈ L.tripleBlocks1 hL := by
  simp only [LoupekineLP1.tripleBlocks2, LoupekineLP1.tripleBlocks1, Finset.mem_image,
    Finset.mem_univ, true_and, cycSucc_injective.eq_iff]

/-- Gadget-based `[k]`-IRDF on an $\ell$-$LP_0$-snark `L`:
- on double gadgets `(j, j + 1)`, assigns `k + 1` to $p_j, q_j, p_{j + 1}, q_{j + 1}$;
- on triple gadgets `(i, i + 1, i + 2, z_m)`, assigns `k + 1` to $s_i, v_i, r_{i + 2}, u_{i + 2},
  z_m$ and `k` to $p_{i + 1}, q_{i + 1}$;
- assigns `0` to all remaining vertices. -/
noncomputable def lp0IndepUpperFn {L : LoupekineLP1 ℓ σ} (hL : L.IsLP0) (k : ℕ) :
    LoupekineVert ℓ σ → ℕ
  | Sum.inl (b, x) =>
      if b ∈ L.tripleBlocks0 hL then (if x = lpS ∨ x = lpV then k + 1 else 0)
      else if b ∈ L.tripleBlocks1 hL then (if x = lpP ∨ x = lpQ then k else 0)
      else if b ∈ L.tripleBlocks2 hL then (if x = lpR ∨ x = lpU then k + 1 else 0)
      else (if x = lpP ∨ x = lpQ then k + 1 else 0)
  | Sum.inr _ => k + 1

private lemma lp0IndepUpperFn_border_eq_zero_of_not_t0 {L : LoupekineLP1 ℓ σ} (hL : L.IsLP0)
    (k : ℕ) {b : Fin ℓ} (hb0 : b ∉ L.tripleBlocks0 hL) {x : Fin 7} (hx : x = lpS ∨ x = lpV) :
    lp0IndepUpperFn hL k (Sum.inl (b, x)) = 0 := by
  have hPQ : ¬ (x = lpP ∨ x = lpQ) := by rcases hx with rfl | rfl <;> decide
  have hRU : ¬ (x = lpR ∨ x = lpU) := by rcases hx with rfl | rfl <;> decide
  simp [lp0IndepUpperFn, hb0, hPQ, hRU]

private lemma lp0IndepUpperFn_border_eq_zero_of_not_t2 {L : LoupekineLP1 ℓ σ} (hL : L.IsLP0)
    (k : ℕ) {b : Fin ℓ} (hb2 : b ∉ L.tripleBlocks2 hL) {x : Fin 7} (hx : x = lpR ∨ x = lpU) :
    lp0IndepUpperFn hL k (Sum.inl (b, x)) = 0 := by
  have hPQ : ¬ (x = lpP ∨ x = lpQ) := by rcases hx with rfl | rfl <;> decide
  have hSV : ¬ (x = lpS ∨ x = lpV) := by rcases hx with rfl | rfl <;> decide
  simp [lp0IndepUpperFn, hb2, hPQ, hSV]

private lemma lp0IndepUpperFn_lpT_eq_zero {L : LoupekineLP1 ℓ σ} (hL : L.IsLP0) (k : ℕ)
    (b : Fin ℓ) : lp0IndepUpperFn hL k (Sum.inl (b, lpT)) = 0 := by
  have h1 : ¬ (lpT = lpS ∨ lpT = lpV) := by decide
  have h2 : ¬ (lpT = lpP ∨ lpT = lpQ) := by decide
  have h3 : ¬ (lpT = lpR ∨ lpT = lpU) := by decide
  simp [lp0IndepUpperFn, h1, h2, h3]

/-- For every $\ell$-$LP_0$-snark `L` and every `k : ℕ`, `lp0IndepUpperFn hL k` is a `[k]`-IRDF of
`L.graph`. -/
theorem isIndepKRomanDomFn_lp0IndepUpperFn {L : LoupekineLP1 ℓ σ} (hL : L.IsLP0) (k : ℕ) :
    IsIndepKRomanDomFn L.graph k (lp0IndepUpperFn hL k) := by
  have hdisj02 := disjoint_tripleBlocks02 hL
  have hdisj12 := disjoint_tripleBlocks12 hL
  refine ⟨isKRomanDomFn_of_forall_lt_exists_adj_succ (fun v ↦ ?_) (fun v hv ↦ ?_),
    fun u hu w hw _ hadj ↦ ?_⟩
  · rcases v with ⟨b, x⟩ | m
    · simp only [lp0IndepUpperFn]; split_ifs <;> omega
    · simp [lp0IndepUpperFn]
  · rcases v with ⟨b, x⟩ | m
    · by_cases hb0 : b ∈ L.tripleBlocks0 hL
      · simp only [lp0IndepUpperFn, hb0, ↓reduceIte] at hv
        obtain ⟨m, hmEq⟩ : ∃ m, L.tripleStart hL m = b := by
          simpa [LoupekineLP1.tripleBlocks0] using hb0
        have hmMem : b ∈ L.linkTriples m := by
          rw [← hmEq, L.linkTriples_eq_tripleStart hL m]; simp
        fin_cases x
        · exact ⟨Sum.inl (b, lpS), Or.inl ⟨rfl, by decide⟩, by simp [lp0IndepUpperFn, hb0]⟩
        · exact ⟨Sum.inl (b, lpV), Or.inl ⟨rfl, by decide⟩, by simp [lp0IndepUpperFn, hb0]⟩
        · exact ⟨Sum.inl (b, lpS), Or.inl ⟨rfl, by decide⟩, by simp [lp0IndepUpperFn, hb0]⟩
        · simp at hv
        · exact ⟨Sum.inr m, ⟨rfl, hmMem⟩, rfl⟩
        · exact ⟨Sum.inl (b, lpV), Or.inl ⟨rfl, by decide⟩, by simp [lp0IndepUpperFn, hb0]⟩
        · simp at hv
      · by_cases hb1 : b ∈ L.tripleBlocks1 hL
        · simp only [lp0IndepUpperFn, hb0, hb1, ↓reduceIte] at hv
          obtain ⟨m, hmEq⟩ : ∃ m, cycSucc (L.tripleStart hL m) = b := by
            simpa [LoupekineLP1.tripleBlocks1] using hb1
          have hmMem : b ∈ L.linkTriples m := by
            rw [← hmEq, L.linkTriples_eq_tripleStart hL m]; simp
          have hpred0 : cycPred b ∈ L.tripleBlocks0 hL := by
            rw [← cycSucc_mem_tripleBlocks1_iff hL, cycSucc_cycPred]; exact hb1
          have hsucc2 : cycSucc b ∈ L.tripleBlocks2 hL :=
            (cycSucc_mem_tripleBlocks2_iff hL b).mpr hb1
          have hsucc_not0 : cycSucc b ∉ L.tripleBlocks0 hL :=
            Finset.disjoint_right.mp hdisj02 hsucc2
          have hsucc_not1 : cycSucc b ∉ L.tripleBlocks1 hL :=
            Finset.disjoint_right.mp hdisj12 hsucc2
          fin_cases x
          · simp at hv
          · simp at hv
          · let src : Fin 7 := if L.plugIntersecting (cycPred b) then lpV else lpS
            have hsrc : src = lpS ∨ src = lpV := by dsimp [src]; split_ifs <;> simp
            refine ⟨Sum.inl (cycPred b, src),
              Or.inr (Or.inr (Or.inl ⟨(cycSucc_cycPred b).symm, ?_⟩)),
              by simp [lp0IndepUpperFn, hpred0, hsrc]⟩
            rw [LoupekineLP1.plugStep_def]; dsimp [src]
            cases L.plugIntersecting (cycPred b) <;> simp
          · let tgt : Fin 7 := if L.plugIntersecting b then lpU else lpR
            have htgt : tgt = lpR ∨ tgt = lpU := by dsimp [tgt]; split_ifs <;> simp
            refine ⟨Sum.inl (cycSucc b, tgt), Or.inr (Or.inl ⟨rfl, ?_⟩),
              by simp [lp0IndepUpperFn, hsucc_not0, hsucc_not1, hsucc2, htgt]⟩
            rw [LoupekineLP1.plugStep_def]; dsimp [tgt]; cases L.plugIntersecting b <;> simp
          · exact ⟨Sum.inr m, ⟨rfl, hmMem⟩, rfl⟩
          · let src : Fin 7 := if L.plugIntersecting (cycPred b) then lpS else lpV
            have hsrc : src = lpS ∨ src = lpV := by dsimp [src]; split_ifs <;> simp
            refine ⟨Sum.inl (cycPred b, src),
              Or.inr (Or.inr (Or.inl ⟨(cycSucc_cycPred b).symm, ?_⟩)),
              by simp [lp0IndepUpperFn, hpred0, hsrc]⟩
            rw [LoupekineLP1.plugStep_def]; dsimp [src]
            cases L.plugIntersecting (cycPred b) <;> simp
          · let tgt : Fin 7 := if L.plugIntersecting b then lpR else lpU
            have htgt : tgt = lpR ∨ tgt = lpU := by dsimp [tgt]; split_ifs <;> simp
            refine ⟨Sum.inl (cycSucc b, tgt), Or.inr (Or.inl ⟨rfl, ?_⟩),
              by simp [lp0IndepUpperFn, hsucc_not0, hsucc_not1, hsucc2, htgt]⟩
            rw [LoupekineLP1.plugStep_def]; dsimp [tgt]; cases L.plugIntersecting b <;> simp
        · by_cases hb2 : b ∈ L.tripleBlocks2 hL
          · simp only [lp0IndepUpperFn, hb0, hb1, hb2, ↓reduceIte] at hv
            obtain ⟨m, hmEq⟩ : ∃ m, cycSucc (cycSucc (L.tripleStart hL m)) = b := by
              simpa [LoupekineLP1.tripleBlocks2] using hb2
            have hmMem : b ∈ L.linkTriples m := by
              rw [← hmEq, L.linkTriples_eq_tripleStart hL m]; simp
            fin_cases x
            · exact ⟨Sum.inl (b, lpU), Or.inl ⟨rfl, by decide⟩,
                by simp [lp0IndepUpperFn, hb0, hb1, hb2]⟩
            · exact ⟨Sum.inl (b, lpR), Or.inl ⟨rfl, by decide⟩,
                by simp [lp0IndepUpperFn, hb0, hb1, hb2]⟩
            · simp at hv
            · exact ⟨Sum.inl (b, lpR), Or.inl ⟨rfl, by decide⟩,
                by simp [lp0IndepUpperFn, hb0, hb1, hb2]⟩
            · exact ⟨Sum.inr m, ⟨rfl, hmMem⟩, rfl⟩
            · simp at hv
            · exact ⟨Sum.inl (b, lpU), Or.inl ⟨rfl, by decide⟩,
                by simp [lp0IndepUpperFn, hb0, hb1, hb2]⟩
          · simp only [lp0IndepUpperFn, hb0, hb1, hb2, ↓reduceIte] at hv
            fin_cases x
            · simp at hv
            · simp at hv
            · exact ⟨Sum.inl (b, lpQ), Or.inl ⟨rfl, by decide⟩,
                by simp [lp0IndepUpperFn, hb0, hb1, hb2]⟩
            · exact ⟨Sum.inl (b, lpP), Or.inl ⟨rfl, by decide⟩,
                by simp [lp0IndepUpperFn, hb0, hb1, hb2]⟩
            · exact ⟨Sum.inl (b, lpP), Or.inl ⟨rfl, by decide⟩,
                by simp [lp0IndepUpperFn, hb0, hb1, hb2]⟩
            · exact ⟨Sum.inl (b, lpP), Or.inl ⟨rfl, by decide⟩,
                by simp [lp0IndepUpperFn, hb0, hb1, hb2]⟩
            · exact ⟨Sum.inl (b, lpQ), Or.inl ⟨rfl, by decide⟩,
                by simp [lp0IndepUpperFn, hb0, hb1, hb2]⟩
    · simp [lp0IndepUpperFn] at hv
  · simp only [mem_activeSet] at hu hw
    rcases u with ⟨i, a⟩ | m₁ <;> rcases w with ⟨j, b⟩ | m₂
    · rcases hadj with ⟨rfl, hab⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, rfl, _⟩
      · by_cases hi0 : i ∈ L.tripleBlocks0 hL
        · simp only [lp0IndepUpperFn, hi0, ↓reduceIte] at hu hw
          have ha : a = lpS ∨ a = lpV := by by_contra h; simp [h] at hu
          have hb : b = lpS ∨ b = lpV := by by_contra h; simp [h] at hw
          exact not_loupekineBlock_adj_sv ha hb hab
        · by_cases hi1 : i ∈ L.tripleBlocks1 hL
          · simp only [lp0IndepUpperFn, hi0, hi1, ↓reduceIte] at hu hw
            have ha : a = lpP ∨ a = lpQ := by by_contra h; simp [h] at hu
            have hb : b = lpP ∨ b = lpQ := by by_contra h; simp [h] at hw
            exact not_loupekineBlock_adj_pq ha hb hab
          · by_cases hi2 : i ∈ L.tripleBlocks2 hL
            · simp only [lp0IndepUpperFn, hi0, hi1, hi2, ↓reduceIte] at hu hw
              have ha : a = lpR ∨ a = lpU := by by_contra h; simp [h] at hu
              have hb : b = lpR ∨ b = lpU := by by_contra h; simp [h] at hw
              exact not_loupekineBlock_adj_ru ha hb hab
            · simp only [lp0IndepUpperFn, hi0, hi1, hi2, ↓reduceIte] at hu hw
              have ha : a = lpP ∨ a = lpQ := by by_contra h; simp [h] at hu
              have hb : b = lpP ∨ b = lpQ := by by_contra h; simp [h] at hw
              exact not_loupekineBlock_adj_pq ha hb hab
      · have ⟨haSV, hbRU⟩ := plugStep_endpoints hp
        by_cases hi0 : i ∈ L.tripleBlocks0 hL
        · have hj1 : cycSucc i ∈ L.tripleBlocks1 hL := (cycSucc_mem_tripleBlocks1_iff hL i).mpr hi0
          have hj_not2 : cycSucc i ∉ L.tripleBlocks2 hL := Finset.disjoint_left.mp hdisj12 hj1
          rw [lp0IndepUpperFn_border_eq_zero_of_not_t2 hL k hj_not2 hbRU] at hw; omega
        · rw [lp0IndepUpperFn_border_eq_zero_of_not_t0 hL k hi0 haSV] at hu; omega
      · have ⟨hbSV, haRU⟩ := plugStep_endpoints hp
        by_cases hj0 : j ∈ L.tripleBlocks0 hL
        · have hi1 : cycSucc j ∈ L.tripleBlocks1 hL := (cycSucc_mem_tripleBlocks1_iff hL j).mpr hj0
          have hi_not2 : cycSucc j ∉ L.tripleBlocks2 hL := Finset.disjoint_left.mp hdisj12 hi1
          rw [lp0IndepUpperFn_border_eq_zero_of_not_t2 hL k hi_not2 haRU] at hu; omega
        · rw [lp0IndepUpperFn_border_eq_zero_of_not_t0 hL k hj0 hbSV] at hw; omega
      · rw [lp0IndepUpperFn_lpT_eq_zero hL k i] at hu; omega
    · rcases hadj with ⟨rfl, -⟩; rw [lp0IndepUpperFn_lpT_eq_zero hL k i] at hu; omega
    · rcases hadj with ⟨rfl, -⟩; rw [lp0IndepUpperFn_lpT_eq_zero hL k j] at hw; omega
    · exact hadj

private lemma block_sum_lp0IndepUpperFn {L : LoupekineLP1 ℓ σ} (hL : L.IsLP0) (k : ℕ)
    (b : Fin ℓ) :
    (∑ x : Fin 7, lp0IndepUpperFn hL k (Sum.inl (b, x))) =
      if b ∈ L.tripleBlocks1 hL then 2 * k else 2 * (k + 1) := by
  have hdisj01 := disjoint_tripleBlocks01 hL
  by_cases hb0 : b ∈ L.tripleBlocks0 hL
  · have hb1 : b ∉ L.tripleBlocks1 hL := Finset.disjoint_left.mp hdisj01 hb0
    simp only [lp0IndepUpperFn, hb0, hb1, ↓reduceIte, sum_fin7_sv]
  · by_cases hb1 : b ∈ L.tripleBlocks1 hL
    · simp only [lp0IndepUpperFn, hb0, hb1, ↓reduceIte, sum_fin7_pq]
    · by_cases hb2 : b ∈ L.tripleBlocks2 hL
      · simp only [lp0IndepUpperFn, hb0, hb1, hb2, ↓reduceIte, sum_fin7_ru]
      · simp only [lp0IndepUpperFn, hb0, hb1, hb2, ↓reduceIte, sum_fin7_pq]

private lemma card_filter_notMem_tripleBlocks1 {L : LoupekineLP1 ℓ σ} (hL : L.IsLP0) :
    (Finset.univ.filter fun x ↦ x ∉ L.tripleBlocks1 hL).card = ℓ - σ := by
  have h : (Finset.univ.filter (· ∈ L.tripleBlocks1 hL)).card +
      (Finset.univ.filter (· ∉ L.tripleBlocks1 hL)).card =
      (Finset.univ : Finset (Fin ℓ)).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter, card_tripleBlocks1 hL, Finset.card_univ,
    Fintype.card_fin] at h
  omega

/-- Total weight of `lp0IndepUpperFn hL k` for `1 ≤ k`:
$\omega(f) = 4(k + 1)p_2 + (5(k + 1) + 2k)\sigma = 2(k + 1)\ell + (k - 1)\sigma$. -/
theorem kRomanWeight_lp0IndepUpperFn {L : LoupekineLP1 ℓ σ} (hL : L.IsLP0) {k : ℕ} (hk : 1 ≤ k) :
    kRomanWeight (lp0IndepUpperFn hL k) = 2 * (k + 1) * ℓ + (k - 1) * σ := by
  have h3σ := L.three_mul_links_le
  rw [kRomanWeight_def, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun b _ ↦ block_sum_lp0IndepUpperFn hL k b, Finset.sum_ite,
    Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp only [lp0IndepUpperFn, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    card_tripleBlocks1 hL, card_filter_notMem_tripleBlocks1 hL, smul_eq_mul]
  zify [hk, show σ ≤ ℓ by omega]
  ring

/-- Improved upper bound $i_{[kR]}(G_L) \le 2(k + 1)\ell + (k - 1)\sigma$ on any $\ell$-$LP_0$-snark
`L` for `1 ≤ k`. -/
theorem indepKRomanDomNum_loupekineLP0_le {L : LoupekineLP1 ℓ σ} (hL : L.IsLP0) {k : ℕ}
    (hk : 1 ≤ k) :
    indepKRomanDomNum L.graph k ≤ 2 * (k + 1) * ℓ + (k - 1) * σ :=
  (indepKRomanDomNum_le_of_isIndepKRomanDomFn (isIndepKRomanDomFn_lp0IndepUpperFn hL k)).trans_eq
    (kRomanWeight_lp0IndepUpperFn hL hk)

/-- Gadget-based `[k]`-RDF on an $\ell$-$LP_0$-snark `L`, replacing
$(p_{i + 1}, q_{i + 1}) \mapsto k$ on triple gadgets by $t_{i + 1} \mapsto k + 1$ so each triple
gadget has weight $6(k + 1)$. -/
noncomputable def lp0RomanUpperFn {L : LoupekineLP1 ℓ σ} (hL : L.IsLP0) (k : ℕ) :
    LoupekineVert ℓ σ → ℕ
  | Sum.inl (b, x) =>
      if b ∈ L.tripleBlocks0 hL then (if x = lpS ∨ x = lpV then k + 1 else 0)
      else if b ∈ L.tripleBlocks1 hL then (if x = lpT then k + 1 else 0)
      else if b ∈ L.tripleBlocks2 hL then (if x = lpR ∨ x = lpU then k + 1 else 0)
      else (if x = lpP ∨ x = lpQ then k + 1 else 0)
  | Sum.inr _ => k + 1

/-- For every $\ell$-$LP_0$-snark `L` and every `k : ℕ`, `lp0RomanUpperFn hL k` is a `[k]`-RDF of
`L.graph`. -/
theorem isKRomanDomFn_lp0RomanUpperFn {L : LoupekineLP1 ℓ σ} (hL : L.IsLP0) (k : ℕ) :
    L.graph.IsKRomanDomFn k (lp0RomanUpperFn hL k) := by
  have hdisj02 := disjoint_tripleBlocks02 hL
  have hdisj12 := disjoint_tripleBlocks12 hL
  refine isKRomanDomFn_of_forall_lt_exists_adj_succ (fun v ↦ ?_) (fun v hv ↦ ?_)
  · rcases v with ⟨b, x⟩ | m
    · simp only [lp0RomanUpperFn]; split_ifs <;> omega
    · simp [lp0RomanUpperFn]
  · rcases v with ⟨b, x⟩ | m
    · by_cases hb0 : b ∈ L.tripleBlocks0 hL
      · simp only [lp0RomanUpperFn, hb0, ↓reduceIte] at hv
        obtain ⟨m, hmEq⟩ : ∃ m, L.tripleStart hL m = b := by
          simpa [LoupekineLP1.tripleBlocks0] using hb0
        have hmMem : b ∈ L.linkTriples m := by
          rw [← hmEq, L.linkTriples_eq_tripleStart hL m]; simp
        fin_cases x
        · exact ⟨Sum.inl (b, lpS), Or.inl ⟨rfl, by decide⟩, by simp [lp0RomanUpperFn, hb0]⟩
        · exact ⟨Sum.inl (b, lpV), Or.inl ⟨rfl, by decide⟩, by simp [lp0RomanUpperFn, hb0]⟩
        · exact ⟨Sum.inl (b, lpS), Or.inl ⟨rfl, by decide⟩, by simp [lp0RomanUpperFn, hb0]⟩
        · simp at hv
        · exact ⟨Sum.inr m, ⟨rfl, hmMem⟩, rfl⟩
        · exact ⟨Sum.inl (b, lpV), Or.inl ⟨rfl, by decide⟩, by simp [lp0RomanUpperFn, hb0]⟩
        · simp at hv
      · by_cases hb1 : b ∈ L.tripleBlocks1 hL
        · simp only [lp0RomanUpperFn, hb0, hb1, ↓reduceIte] at hv
          have hpred0 : cycPred b ∈ L.tripleBlocks0 hL := by
            rw [← cycSucc_mem_tripleBlocks1_iff hL, cycSucc_cycPred]; exact hb1
          have hsucc2 : cycSucc b ∈ L.tripleBlocks2 hL :=
            (cycSucc_mem_tripleBlocks2_iff hL b).mpr hb1
          have hsucc_not0 : cycSucc b ∉ L.tripleBlocks0 hL :=
            Finset.disjoint_right.mp hdisj02 hsucc2
          have hsucc_not1 : cycSucc b ∉ L.tripleBlocks1 hL :=
            Finset.disjoint_right.mp hdisj12 hsucc2
          fin_cases x
          · exact ⟨Sum.inl (b, lpT), Or.inl ⟨rfl, by decide⟩,
              by simp [lp0RomanUpperFn, hb0, hb1]⟩
          · exact ⟨Sum.inl (b, lpT), Or.inl ⟨rfl, by decide⟩,
              by simp [lp0RomanUpperFn, hb0, hb1]⟩
          · let src : Fin 7 := if L.plugIntersecting (cycPred b) then lpV else lpS
            have hsrc : src = lpS ∨ src = lpV := by dsimp [src]; split_ifs <;> simp
            refine ⟨Sum.inl (cycPred b, src),
              Or.inr (Or.inr (Or.inl ⟨(cycSucc_cycPred b).symm, ?_⟩)),
              by simp [lp0RomanUpperFn, hpred0, hsrc]⟩
            rw [LoupekineLP1.plugStep_def]; dsimp [src]
            cases L.plugIntersecting (cycPred b) <;> simp
          · let tgt : Fin 7 := if L.plugIntersecting b then lpU else lpR
            have htgt : tgt = lpR ∨ tgt = lpU := by dsimp [tgt]; split_ifs <;> simp
            refine ⟨Sum.inl (cycSucc b, tgt), Or.inr (Or.inl ⟨rfl, ?_⟩),
              by simp [lp0RomanUpperFn, hsucc_not0, hsucc_not1, hsucc2, htgt]⟩
            rw [LoupekineLP1.plugStep_def]; dsimp [tgt]; cases L.plugIntersecting b <;> simp
          · simp at hv
          · let src : Fin 7 := if L.plugIntersecting (cycPred b) then lpS else lpV
            have hsrc : src = lpS ∨ src = lpV := by dsimp [src]; split_ifs <;> simp
            refine ⟨Sum.inl (cycPred b, src),
              Or.inr (Or.inr (Or.inl ⟨(cycSucc_cycPred b).symm, ?_⟩)),
              by simp [lp0RomanUpperFn, hpred0, hsrc]⟩
            rw [LoupekineLP1.plugStep_def]; dsimp [src]
            cases L.plugIntersecting (cycPred b) <;> simp
          · let tgt : Fin 7 := if L.plugIntersecting b then lpR else lpU
            have htgt : tgt = lpR ∨ tgt = lpU := by dsimp [tgt]; split_ifs <;> simp
            refine ⟨Sum.inl (cycSucc b, tgt), Or.inr (Or.inl ⟨rfl, ?_⟩),
              by simp [lp0RomanUpperFn, hsucc_not0, hsucc_not1, hsucc2, htgt]⟩
            rw [LoupekineLP1.plugStep_def]; dsimp [tgt]; cases L.plugIntersecting b <;> simp
        · by_cases hb2 : b ∈ L.tripleBlocks2 hL
          · simp only [lp0RomanUpperFn, hb0, hb1, hb2, ↓reduceIte] at hv
            obtain ⟨m, hmEq⟩ : ∃ m, cycSucc (cycSucc (L.tripleStart hL m)) = b := by
              simpa [LoupekineLP1.tripleBlocks2] using hb2
            have hmMem : b ∈ L.linkTriples m := by
              rw [← hmEq, L.linkTriples_eq_tripleStart hL m]; simp
            fin_cases x
            · exact ⟨Sum.inl (b, lpU), Or.inl ⟨rfl, by decide⟩,
                by simp [lp0RomanUpperFn, hb0, hb1, hb2]⟩
            · exact ⟨Sum.inl (b, lpR), Or.inl ⟨rfl, by decide⟩,
                by simp [lp0RomanUpperFn, hb0, hb1, hb2]⟩
            · simp at hv
            · exact ⟨Sum.inl (b, lpR), Or.inl ⟨rfl, by decide⟩,
                by simp [lp0RomanUpperFn, hb0, hb1, hb2]⟩
            · exact ⟨Sum.inr m, ⟨rfl, hmMem⟩, rfl⟩
            · simp at hv
            · exact ⟨Sum.inl (b, lpU), Or.inl ⟨rfl, by decide⟩,
                by simp [lp0RomanUpperFn, hb0, hb1, hb2]⟩
          · simp only [lp0RomanUpperFn, hb0, hb1, hb2, ↓reduceIte] at hv
            fin_cases x
            · simp at hv
            · simp at hv
            · exact ⟨Sum.inl (b, lpQ), Or.inl ⟨rfl, by decide⟩,
                by simp [lp0RomanUpperFn, hb0, hb1, hb2]⟩
            · exact ⟨Sum.inl (b, lpP), Or.inl ⟨rfl, by decide⟩,
                by simp [lp0RomanUpperFn, hb0, hb1, hb2]⟩
            · exact ⟨Sum.inl (b, lpP), Or.inl ⟨rfl, by decide⟩,
                by simp [lp0RomanUpperFn, hb0, hb1, hb2]⟩
            · exact ⟨Sum.inl (b, lpP), Or.inl ⟨rfl, by decide⟩,
                by simp [lp0RomanUpperFn, hb0, hb1, hb2]⟩
            · exact ⟨Sum.inl (b, lpQ), Or.inl ⟨rfl, by decide⟩,
                by simp [lp0RomanUpperFn, hb0, hb1, hb2]⟩
    · simp [lp0RomanUpperFn] at hv

private lemma block_sum_lp0RomanUpperFn {L : LoupekineLP1 ℓ σ} (hL : L.IsLP0) (k : ℕ)
    (b : Fin ℓ) :
    (∑ x : Fin 7, lp0RomanUpperFn hL k (Sum.inl (b, x))) =
      if b ∈ L.tripleBlocks1 hL then k + 1 else 2 * (k + 1) := by
  have hdisj01 := disjoint_tripleBlocks01 hL
  by_cases hb0 : b ∈ L.tripleBlocks0 hL
  · have hb1 : b ∉ L.tripleBlocks1 hL := Finset.disjoint_left.mp hdisj01 hb0
    simp only [lp0RomanUpperFn, hb0, hb1, ↓reduceIte, sum_fin7_sv]
  · by_cases hb1 : b ∈ L.tripleBlocks1 hL
    · simp only [lp0RomanUpperFn, hb0, hb1, ↓reduceIte, sum_fin7_t]
    · by_cases hb2 : b ∈ L.tripleBlocks2 hL
      · simp only [lp0RomanUpperFn, hb0, hb1, hb2, ↓reduceIte, sum_fin7_ru]
      · simp only [lp0RomanUpperFn, hb0, hb1, hb2, ↓reduceIte, sum_fin7_pq]

/-- Total weight of `lp0RomanUpperFn hL k`:
$\omega(f) = 4(k + 1)p_2 + 6(k + 1)\sigma = 2(k + 1)\ell$. -/
@[simp] theorem kRomanWeight_lp0RomanUpperFn {L : LoupekineLP1 ℓ σ} (hL : L.IsLP0) (k : ℕ) :
    kRomanWeight (lp0RomanUpperFn hL k) = 2 * (k + 1) * ℓ := by
  have h3σ := L.three_mul_links_le
  rw [kRomanWeight_def, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun b _ ↦ block_sum_lp0RomanUpperFn hL k b, Finset.sum_ite,
    Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp only [lp0RomanUpperFn, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    card_tripleBlocks1 hL, card_filter_notMem_tripleBlocks1 hL, smul_eq_mul]
  zify [show σ ≤ ℓ by omega]
  ring

/-- `[k]`-Roman domination upper bound $\gamma_{[kR]}(G_L) \le 2(k + 1)\ell$ on any
$\ell$-$LP_0$-snark `L` and every `k : ℕ`. -/
theorem kRomanDomNum_loupekineLP0_le {L : LoupekineLP1 ℓ σ} (hL : L.IsLP0) (k : ℕ) :
    L.graph.kRomanDomNum k ≤ 2 * (k + 1) * ℓ :=
  (L.graph.kRomanDomNum_le_of_isKRomanDomFn (isKRomanDomFn_lp0RomanUpperFn hL k)).trans_eq
    (kRomanWeight_lp0RomanUpperFn hL k)

end LP0UpperBounds

/-! ### 3. Domination and Independent `[k]`-Roman Lower Bounds on $\ell$-$LP_0$-Snarks -/

section LP0LowerBounds

variable {ℓ σ : ℕ}

private lemma inl_ne_of_snd_ne {i : Fin ℓ} {a b : Fin 7} (h : a ≠ b) :
    (Sum.inl (i, a) : LoupekineVert ℓ σ) ≠ Sum.inl (i, b) :=
  fun hEq ↦ h (Prod.mk.inj (Sum.inl.inj hEq)).2

private lemma inl_ne_of_fst_ne {i j : Fin ℓ} (h : i ≠ j) (a b : Fin 7) :
    (Sum.inl (i, a) : LoupekineVert ℓ σ) ≠ Sum.inl (j, b) :=
  fun hEq ↦ h (Prod.mk.inj (Sum.inl.inj hEq)).1

private lemma card_closedNeighbor_inter_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] (S : Finset V) {w u₁ u₂ u₃ : V}
    (hN : G.neighborFinset w = {u₁, u₂, u₃}) (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃) :
    (G.closedNeighborFinset w ∩ S).card =
      (if w ∈ S then 1 else 0) + (if u₁ ∈ S then 1 else 0) +
        (if u₂ ∈ S then 1 else 0) + (if u₃ ∈ S then 1 else 0) := by
  have hw_not : w ∉ ({u₁, u₂, u₃} : Finset V) := by
    rw [← hN]; exact G.notMem_neighborFinset_self w
  have heq : (G.closedNeighborFinset w ∩ S).card =
      ∑ x ∈ G.closedNeighborFinset w, if x ∈ S then 1 else 0 := by
    rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
  rw [heq, G.closedNeighborFinset_def w, hN, Finset.sum_insert hw_not,
    Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
  ring

private lemma block_code_arith {p q r s t u v eR eS z eU eV : ℕ}
    (hp0 : p ≤ 1) (hq0 : q ≤ 1) (hr0 : r ≤ 1) (hs0 : s ≤ 1) (ht0 : t ≤ 1)
    (hu0 : u ≤ 1) (hv0 : v ≤ 1) (heR0 : eR ≤ 1) (heS0 : eS ≤ 1) (hz0 : z ≤ 1)
    (heU0 : eU ≤ 1) (heV0 : eV ≤ 1)
    (hp : 1 = p + t + s + u) (hq : 1 = q + t + r + v)
    (hr : 1 = r + q + s + eR) (hs : 1 = s + r + p + eS) (ht : 1 = t + p + q + z)
    (hu : 1 = u + v + p + eU) (hv : 1 = v + u + q + eV) :
    (r = 0 ∧ s = 0 ∧ u = 0 ∧ v = 0 ∧ eR = 1 ∧ eS = 1 ∧ z = 0) ∨
    (r = 1 ∧ s = 0 ∧ u = 1 ∧ v = 0 ∧ eR = 0 ∧ eS = 0 ∧ z = 1) ∨
    (r = 0 ∧ s = 1 ∧ u = 0 ∧ v = 1 ∧ eR = 0 ∧ eS = 0 ∧ z = 1) := by
  rcases (by omega : t = 1 ∨ t = 0) with rfl | rfl
  · exact Or.inl (by omega)
  · rcases (by omega : r = 1 ∨ r = 0) with rfl | rfl
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))

private lemma triple_code_contradiction {r₀ s₀ eR₀ eS₀ r₁ s₁ eR₁ eS₁ r₂ s₂ eR₂ eS₂ z : ℕ}
    (h0 : (r₀ = 0 ∧ s₀ = 0 ∧ eR₀ = 1 ∧ eS₀ = 1 ∧ z = 0) ∨
          (r₀ = 1 ∧ s₀ = 0 ∧ eR₀ = 0 ∧ eS₀ = 0 ∧ z = 1) ∨
          (r₀ = 0 ∧ s₀ = 1 ∧ eR₀ = 0 ∧ eS₀ = 0 ∧ z = 1))
    (h1 : (r₁ = 0 ∧ s₁ = 0 ∧ eR₁ = 1 ∧ eS₁ = 1 ∧ z = 0) ∨
          (r₁ = 1 ∧ s₁ = 0 ∧ eR₁ = 0 ∧ eS₁ = 0 ∧ z = 1) ∨
          (r₁ = 0 ∧ s₁ = 1 ∧ eR₁ = 0 ∧ eS₁ = 0 ∧ z = 1))
    (h2 : (r₂ = 0 ∧ s₂ = 0 ∧ eR₂ = 1 ∧ eS₂ = 1 ∧ z = 0) ∨
          (r₂ = 1 ∧ s₂ = 0 ∧ eR₂ = 0 ∧ eS₂ = 0 ∧ z = 1) ∨
          (r₂ = 0 ∧ s₂ = 1 ∧ eR₂ = 0 ∧ eS₂ = 0 ∧ z = 1))
    (hs01 : eS₀ = r₁) (hr10 : eR₁ = s₀) (hs12 : eS₁ = r₂) (hr21 : eR₂ = s₁) : False := by
  omega

private lemma block_perfect_code_types (L : LoupekineLP1 ℓ σ) (S : Finset (LoupekineVert ℓ σ))
    (huniq : ∀ w : LoupekineVert ℓ σ, (L.graph.closedNeighborFinset w ∩ S).card = 1)
    {i : Fin ℓ} {m : Fin σ} (hm : i ∈ L.linkTriples m) :
    let ind (x : LoupekineVert ℓ σ) : ℕ := if x ∈ S then 1 else 0
    let r := ind (Sum.inl (i, lpR))
    let s := ind (Sum.inl (i, lpS))
    let u := ind (Sum.inl (i, lpU))
    let v := ind (Sum.inl (i, lpV))
    let eR := ind (Sum.inl (cycPred i, if L.plugIntersecting (cycPred i) then lpV else lpS))
    let eS := ind (Sum.inl (cycSucc i, if L.plugIntersecting i then lpU else lpR))
    let z := ind (Sum.inr m)
    u = r ∧ v = s ∧
      ((r = 0 ∧ s = 0 ∧ eR = 1 ∧ eS = 1 ∧ z = 0) ∨
       (r = 1 ∧ s = 0 ∧ eR = 0 ∧ eS = 0 ∧ z = 1) ∨
       (r = 0 ∧ s = 1 ∧ eR = 0 ∧ eS = 0 ∧ z = 1)) := by
  have hℓ2 : 2 ≤ ℓ := by have := L.three_le; omega
  have hle (x : LoupekineVert ℓ σ) : (if x ∈ S then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have hcases := block_code_arith
    (hle (Sum.inl (i, lpP))) (hle (Sum.inl (i, lpQ))) (hle (Sum.inl (i, lpR)))
    (hle (Sum.inl (i, lpS))) (hle (Sum.inl (i, lpT))) (hle (Sum.inl (i, lpU)))
    (hle (Sum.inl (i, lpV)))
    (hle (Sum.inl (cycPred i, if L.plugIntersecting (cycPred i) then lpV else lpS)))
    (hle (Sum.inl (cycSucc i, if L.plugIntersecting i then lpU else lpR)))
    (hle (Sum.inr m))
    (hle (Sum.inl (cycPred i, if L.plugIntersecting (cycPred i) then lpS else lpV)))
    (hle (Sum.inl (cycSucc i, if L.plugIntersecting i then lpR else lpU)))
    ((huniq (Sum.inl (i, lpP))).symm.trans (card_closedNeighbor_inter_eq_sum L.graph S
      (L.neighborFinset_lpP i) (inl_ne_of_snd_ne (by decide)) (inl_ne_of_snd_ne (by decide))
      (inl_ne_of_snd_ne (by decide))))
    ((huniq (Sum.inl (i, lpQ))).symm.trans (card_closedNeighbor_inter_eq_sum L.graph S
      (L.neighborFinset_lpQ i) (inl_ne_of_snd_ne (by decide)) (inl_ne_of_snd_ne (by decide))
      (inl_ne_of_snd_ne (by decide))))
    ((huniq (Sum.inl (i, lpR))).symm.trans (card_closedNeighbor_inter_eq_sum L.graph S
      (L.neighborFinset_lpR i) (inl_ne_of_snd_ne (by decide))
      (inl_ne_of_fst_ne (cycPred_ne_self hℓ2 i).symm _ _)
      (inl_ne_of_fst_ne (cycPred_ne_self hℓ2 i).symm _ _)))
    ((huniq (Sum.inl (i, lpS))).symm.trans (card_closedNeighbor_inter_eq_sum L.graph S
      (L.neighborFinset_lpS i) (inl_ne_of_snd_ne (by decide))
      (inl_ne_of_fst_ne (cycSucc_ne_self hℓ2 i).symm _ _)
      (inl_ne_of_fst_ne (cycSucc_ne_self hℓ2 i).symm _ _)))
    ((huniq (Sum.inl (i, lpT))).symm.trans (card_closedNeighbor_inter_eq_sum L.graph S
      (L.neighborFinset_lpT_of_mem hm) (inl_ne_of_snd_ne (by decide))
      Sum.inl_ne_inr Sum.inl_ne_inr))
    ((huniq (Sum.inl (i, lpU))).symm.trans (card_closedNeighbor_inter_eq_sum L.graph S
      (L.neighborFinset_lpU i) (inl_ne_of_snd_ne (by decide))
      (inl_ne_of_fst_ne (cycPred_ne_self hℓ2 i).symm _ _)
      (inl_ne_of_fst_ne (cycPred_ne_self hℓ2 i).symm _ _)))
    ((huniq (Sum.inl (i, lpV))).symm.trans (card_closedNeighbor_inter_eq_sum L.graph S
      (L.neighborFinset_lpV i) (inl_ne_of_snd_ne (by decide))
      (inl_ne_of_fst_ne (cycSucc_ne_self hℓ2 i).symm _ _)
      (inl_ne_of_fst_ne (cycSucc_ne_self hℓ2 i).symm _ _)))
  dsimp only
  rcases hcases with ⟨hr, hs, hu, hv, heR, heS, hz⟩ | ⟨hr, hs, hu, hv, heR, heS, hz⟩ |
      ⟨hr, hs, hu, hv, heR, heS, hz⟩
  · exact ⟨hu.trans hr.symm, hv.trans hs.symm, Or.inl ⟨hr, hs, heR, heS, hz⟩⟩
  · exact ⟨hu.trans hr.symm, hv.trans hs.symm, Or.inr (Or.inl ⟨hr, hs, heR, heS, hz⟩)⟩
  · exact ⟨hu.trans hr.symm, hv.trans hs.symm, Or.inr (Or.inr ⟨hr, hs, heR, heS, hz⟩)⟩

/-- Pereira's domination lower bound $\lfloor (7\ell + \sigma)/4 \rfloor + 1 \le \gamma(G_L)$ on
every $\ell$-$LP_0$-snark `L`, proved under standard Lean axioms. -/
theorem dominationNumber_loupekineLP0_ge {L : LoupekineLP1 ℓ σ} (hL : L.IsLP0) :
    (7 * ℓ + σ) / 4 + 1 ≤ L.graph.dominationNumber := by
  classical
  obtain ⟨S, hdom, hScard⟩ := L.graph.exists_isDominatingSet_card_eq_dominationNumber
  rw [← hScard]
  have hpos : ∀ w : LoupekineVert ℓ σ, 1 ≤ (L.graph.closedNeighborFinset w ∩ S).card := by
    intro w
    by_cases hwS : w ∈ S
    · exact Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr
        ⟨by simp [L.graph.closedNeighborFinset_def], hwS⟩⟩
    · obtain ⟨x, hxS, hadj⟩ := hdom w hwS
      exact Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr
        ⟨by simp [L.graph.closedNeighborFinset_def, hadj], hxS⟩⟩
  have hcard4 : ∀ x : LoupekineVert ℓ σ, (L.graph.closedNeighborFinset x).card = 4 := fun x ↦ by
    rw [L.graph.closedNeighborFinset_def x,
      Finset.card_insert_of_notMem (L.graph.notMem_neighborFinset_self x),
      L.graph.card_neighborFinset_eq_degree, L.isRegularOfDegree_graph x]
  have hsum : (∑ w : LoupekineVert ℓ σ, (L.graph.closedNeighborFinset w ∩ S).card) =
      4 * S.card := by
    have hrew : ∀ w : LoupekineVert ℓ σ, (L.graph.closedNeighborFinset w ∩ S).card =
        ∑ x ∈ S, if w ∈ L.graph.closedNeighborFinset x then 1 else 0 := fun w ↦ by
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
      exact Finset.sum_congr rfl fun x _ ↦ by
        simp [L.graph.closedNeighborFinset_def, eq_comm, adj_comm]
    rw [Finset.sum_congr rfl fun w _ ↦ hrew w, Finset.sum_comm]
    have hinner : ∀ x ∈ S,
        (∑ w : LoupekineVert ℓ σ, if w ∈ L.graph.closedNeighborFinset x then 1 else 0) = 4 :=
      fun x _ ↦ by
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, hcard4 x]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
  have hn_le : 7 * ℓ + σ ≤ 4 * S.card := by
    have h1 : (∑ _w : LoupekineVert ℓ σ, 1) ≤
        ∑ w : LoupekineVert ℓ σ, (L.graph.closedNeighborFinset w ∩ S).card :=
      Finset.sum_le_sum fun w _ ↦ hpos w
    rw [Finset.sum_const, Finset.card_univ, card_loupekineVert, smul_eq_mul, mul_one, hsum] at h1
    exact h1
  obtain ⟨a, rfl⟩ := L.odd_blocks
  obtain ⟨b, rfl⟩ := L.odd_links
  by_contra! hlt
  have hEq4 : 4 * S.card = 7 * (2 * a + 1) + (2 * b + 1) := by omega
  have huniq : ∀ w : LoupekineVert (2 * a + 1) (2 * b + 1),
      (L.graph.closedNeighborFinset w ∩ S).card = 1 := by
    have hsum_eq : (∑ w : LoupekineVert (2 * a + 1) (2 * b + 1),
        (L.graph.closedNeighborFinset w ∩ S).card) =
        ∑ _w : LoupekineVert (2 * a + 1) (2 * b + 1), 1 := by
      rw [hsum, hEq4, Finset.sum_const, Finset.card_univ, card_loupekineVert, smul_eq_mul, mul_one]
    exact fun w ↦ ((Finset.sum_eq_sum_iff_of_le fun u _ ↦ hpos u).mp hsum_eq.symm w
      (Finset.mem_univ w)).symm
  let m₀ : Fin (2 * b + 1) := ⟨0, by omega⟩
  let i₀ := L.tripleStart hL m₀
  let i₁ := cycSucc i₀
  let i₂ := cycSucc i₁
  have hm₀ : i₀ ∈ L.linkTriples m₀ := by rw [L.linkTriples_eq_tripleStart hL m₀]; simp [i₀]
  have hm₁ : i₁ ∈ L.linkTriples m₀ := by rw [L.linkTriples_eq_tripleStart hL m₀]; simp [i₀, i₁]
  have hm₂ : i₂ ∈ L.linkTriples m₀ := by rw [L.linkTriples_eq_tripleStart hL m₀]; simp [i₀, i₁, i₂]
  obtain ⟨_, hv0, h0⟩ := block_perfect_code_types L S huniq hm₀
  obtain ⟨hu1, hv1, h1⟩ := block_perfect_code_types L S huniq hm₁
  obtain ⟨hu2, _, h2⟩ := block_perfect_code_types L S huniq hm₂
  have hs01 : (if (Sum.inl (cycSucc i₀, if L.plugIntersecting i₀ then lpU else lpR) :
      LoupekineVert (2 * a + 1) (2 * b + 1)) ∈ S then 1 else 0) =
      (if Sum.inl (i₁, lpR) ∈ S then 1 else 0) := by
    change (if Sum.inl (i₁, if L.plugIntersecting i₀ then lpU else lpR) ∈ S then 1 else 0) = _
    cases L.plugIntersecting i₀ <;> simp [hu1]
  have hr10 : (if (Sum.inl (cycPred i₁, if L.plugIntersecting (cycPred i₁) then lpV else lpS) :
      LoupekineVert (2 * a + 1) (2 * b + 1)) ∈ S then 1 else 0) =
      (if Sum.inl (i₀, lpS) ∈ S then 1 else 0) := by
    rw [show cycPred i₁ = i₀ from cycPred_cycSucc i₀]
    cases L.plugIntersecting i₀ <;> simp [hv0]
  have hs12 : (if (Sum.inl (cycSucc i₁, if L.plugIntersecting i₁ then lpU else lpR) :
      LoupekineVert (2 * a + 1) (2 * b + 1)) ∈ S then 1 else 0) =
      (if Sum.inl (i₂, lpR) ∈ S then 1 else 0) := by
    change (if Sum.inl (i₂, if L.plugIntersecting i₁ then lpU else lpR) ∈ S then 1 else 0) = _
    cases L.plugIntersecting i₁ <;> simp [hu2]
  have hr21 : (if (Sum.inl (cycPred i₂, if L.plugIntersecting (cycPred i₂) then lpV else lpS) :
      LoupekineVert (2 * a + 1) (2 * b + 1)) ∈ S then 1 else 0) =
      (if Sum.inl (i₁, lpS) ∈ S then 1 else 0) := by
    rw [show cycPred i₂ = i₁ from cycPred_cycSucc i₁]
    cases L.plugIntersecting i₁ <;> simp [hv1]
  exact triple_code_contradiction h0 h1 h2 hs01 hr10 hs12 hr21

private lemma nat_ceil_div_four (m : ℕ) : Nat.ceil ((m : ℝ) / 4) = (m + 3) / 4 := by
  apply le_antisymm
  · rw [Nat.ceil_le]
    have hle : (m : ℝ) ≤ (((m + 3) / 4 : ℕ) : ℝ) * 4 := by
      exact_mod_cast (by omega : m ≤ (m + 3) / 4 * 4)
    linarith
  · have hle : (m : ℝ) / 4 ≤ (Nat.ceil ((m : ℝ) / 4) : ℝ) := Nat.le_ceil _
    have hmul : (m : ℝ) ≤ (4 * Nat.ceil ((m : ℝ) / 4) : ℕ) := by push_cast; linarith
    have hnat : m ≤ 4 * Nat.ceil ((m : ℝ) / 4) := Nat.cast_le.mp hmul
    omega

/-- Natural-number ceiling form of the lower bound on $i_{[kR]}(G_L)$ for any $\ell$-$LP_0$-snark
`L` and `4 ≤ k`: $\lceil (k + 1)(7\ell + \sigma)/4 \rceil + 1 \le i_{[kR]}(G_L)$. -/
theorem div_add_one_le_indepKRomanDomNum_loupekineLP0 {L : LoupekineLP1 ℓ σ} (hL : L.IsLP0)
    {k : ℕ} (hk : 4 ≤ k) :
    ((k + 1) * (7 * ℓ + σ) + 3) / 4 + 1 ≤ indepKRomanDomNum L.graph k := by
  by_contra! hlt
  let M : ℕ := (k + 1) * (7 * ℓ + σ)
  have hle4 : 4 * indepKRomanDomNum L.graph k ≤ M + 3 := by dsimp [M]; omega
  obtain ⟨f, hf⟩ := exists_isMinIndepKRomanDomFn L.graph k
  have hcubic := mul_card_levelFinset_k_add_le_of_isRegularOfDegree_three (by omega)
    L.isRegularOfDegree_graph hf
  rw [card_loupekineVert, show 2 * (k + 1) * (7 * ℓ + σ) = 2 * M by dsimp [M]; ring] at hcubic
  have h3k : 7 ≤ 3 * k - 5 := by omega
  have hVk_zero : (levelFinset f k).card = 0 := by nlinarith
  have hIndepGraph : IsIndepKRomanGraph L.graph k :=
    (isIndepKRomanGraph_iff_exists_levelFinset_eq_empty L.graph (by omega)).mpr
      ⟨f, hf, Finset.card_eq_zero.mp hVk_zero⟩
  have hdom_ge := dominationNumber_loupekineLP0_ge hL
  have hind_ge := L.graph.dominationNumber_le_indepDominationNumber
  have hEq := isIndepKRomanGraph_iff.mp hIndepGraph
  obtain ⟨a, rfl⟩ := L.odd_blocks
  obtain ⟨b, rfl⟩ := L.odd_links
  let N : ℕ := 7 * (2 * a + 1) + (2 * b + 1)
  have hlower : (k + 1) * (N / 4 + 1) ≤ indepKRomanDomNum L.graph k := by
    rw [hEq]
    exact Nat.mul_le_mul_left (k + 1) (hdom_ge.trans hind_ge)
  have hdiv1 : N + 2 ≤ 4 * (N / 4 + 1) := by dsimp [N]; omega
  have hdiv2 : 4 * indepKRomanDomNum L.graph k ≤ (k + 1) * N + 3 := hle4
  nlinarith

/-- Lower bound $\left\lceil \frac{(k + 1)(7\ell + \sigma)}{4} \right\rceil + 1 \le i_{[kR]}(G_L)$
for every $\ell$-$LP_0$-snark `L` and every integer `4 ≤ k` (also resolving the half-integer subcase
$7\ell + \sigma \equiv 2 \pmod{4}$ with $k$ even via the cubic level-set bound $|V_k| = 0$). -/
theorem lower_bound_indepKRomanDomNum_loupekineLP0 {L : LoupekineLP1 ℓ σ} (hL : L.IsLP0)
    {k : ℕ} (hk : 4 ≤ k) :
    Nat.ceil (((k + 1 : ℝ) * (7 * ℓ + σ)) / 4) + 1 ≤ indepKRomanDomNum L.graph k := by
  have hcast : ((k + 1 : ℝ) * (7 * ℓ + σ)) = (((k + 1) * (7 * ℓ + σ) : ℕ) : ℝ) := by
    push_cast; ring
  rw [hcast, nat_ceil_div_four]
  exact div_add_one_le_indepKRomanDomNum_loupekineLP0 hL hk

end LP0LowerBounds

end Papers.arxiv_2406_11688
