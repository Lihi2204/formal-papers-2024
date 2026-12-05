module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asish Mukhopadhyay, Daniel John, Lucas
   Sarweh, "On generating $k$-factorable graphic sequences with connected (resp.no connected)
   $k$-factors", arXiv:2410.18999 (v1), https://arxiv.org/abs/2410.18999. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18999.ConnectedKFactors
public import Papers.arxiv_2410_18999.ErdosGallai
public import Papers.arxiv_2410_18999.KunduKFactor

/-!
# Section 3: Disconnected $k$-Factorable Graphic Sequences (`arXiv:2410.18999v1`)

This module formalizes Section 3 (Proposition 1, the constructive apex-saturation realizations,
Subsections 3.1–3.3 Claims for $k = 2$, $k = 3$, and $k = s$, Algorithm 3, and the concrete
examples from Figures 5–9) of Mukhopadhyay, John, and Sarweh (`arXiv:2410.18999v1`), as well as the
3-factorability verification for Example 1 (`ex1Seq` from Section 2):

1. **Proposition 1 (`arXiv:2410.18999v1`, Section 3, lines 268–270)**:
   - `satisfiesErdosGallai_const`: the constant sequence $(r, \dots, r)$ of length $n$ satisfies all
     Erdős–Gallai inequalities whenever $r < n$.
   - `isGraphical_const_of_lt_of_even_mul`, `exists_isRegularOfDegree_of_lt_of_even_mul`, and
     `exists_isRegularOfDegree_of_le_pred_of_even_mul`: an $r$-regular simple graph on $n$ vertices
     exists whenever $r \le n - 1$ and $nr$ is even.
2. **Constructive apex-saturation graphs (Section 3, lines 278–290, 369–373, 381–385)**:
   - `apexSaturatedGraph` and `isRealization_apexSaturatedGraph`: saturating the first $s$ vertices
     of degree $n - 1$ and the last $s$ vertices of degree $s$ around an $(x - s)$-regular graph on
     the middle $n - 2s$ vertices realizes `disconnectedSeq n s x`.
   - `reducedApexSaturatedGraph` and `isRealization_reducedApexSaturatedGraph`: saturating the
     first $s$ vertices of degree $n - s - 1$ among the active $n - s$ vertices around an
     $(x - 2s)$-regular graph on the middle $n - 2s$ vertices (with the last $s$ vertices isolated)
     realizes `fun i ↦ disconnectedSeq n s x i - s`.
   - `isGraphical_disconnectedSeq` and `isGraphical_disconnectedSeq_sub`.
3. **Subsections 3.1–3.3 Claims and Algorithm 3**:
   - `disconnectedSeq_isKFactorable_and_no_connected_kFactor`: general master theorem combining the
     apex-saturation realizations, Conjecture 1 (`isKFactorableSequence_iff_isGraphical_sub`), and
     the Rao–Rao obstruction (`not_hasConnectedKFactor_of_not_raoInequalityAt`).
   - `claim_case_k_eq_two` (Subsection 3.1 Claim, $k = 2$, lines 274–276).
   - `claim1_case_k_eq_three` (Subsection 3.2 Claim 1, $k = 3$, lines 365–367).
   - `claim2_case_k_eq_s` (Subsection 3.3 Claim 2, $k = s$, lines 377–379).
   - `algorithm3_range_and_soundness` (Algorithm 3, lines 389–408).
4. **Concrete examples (Figures 5–9 and Example 1)**:
   - `disconnectedSeq 16 2 6` (lines 292–320, Figs. 5–7).
   - `disconnectedSeq 10 3 6` and `disconnectedSeq 10 3 5` (lines 327–355, Figs. 8–9), including
     the explicit graphs `fig8Graph`, `fig8SubGraph`, and `fig9Factor` and the two-component
     domination relation $C_1 \to C_2$ (`componentDominates_fig8Graph`).
   - `isKFactorableSequence_ex1Seq`: verification that `ex1Seq` from Section 2 (Example 1, Fig. 2)
     is 3-factorable.
-/

@[expose] public section

namespace Papers.arxiv_2410_18999

open Finset SimpleGraph

/-! ### 1. Proposition 1: Existence of $r$-Regular Graphs (Section 3, lines 268–270) -/

/-- For any `n r : ℕ` with `r < n`, the constant degree sequence `fun _ : Fin n ↦ r` satisfies the
Erdős–Gallai inequalities (`SatisfiesErdosGallai`). -/
theorem satisfiesErdosGallai_const {n r : ℕ} (hr : r < n) :
    SatisfiesErdosGallai (fun _ : Fin n ↦ r) := by
  intro k hk1 hkn
  rw [SimpleGraph.isErdosGallaiPrefix_iff]
  let S : Finset (Fin n) := univ.filter (fun i : Fin n ↦ i.val < k)
  let S' : Finset (Fin n) := univ.filter (fun i : Fin n ↦ k ≤ i.val)
  have hScard : #S = k := card_filter_val_lt hkn
  have hS'card : #S' = n - k := by
    have hcompl : S' = Sᶜ := by
      ext i
      simp [S, S']
    rw [hcompl, Finset.card_compl, Fintype.card_fin, hScard]
  have hlhs : ∑ _i ∈ S, r = k * r := by
    rw [sum_const, smul_eq_mul, hScard]
  have hrhs : ∑ _i ∈ S', min k r = (n - k) * min k r := by
    rw [sum_const, smul_eq_mul, hS'card]
  change ∑ _i ∈ S, r ≤ k * (k - 1) + ∑ _i ∈ S', min k r
  rw [hlhs, hrhs]
  rcases le_total k r with hkr | hrk
  · rw [Nat.min_eq_left hkr]
    have h1 : k * r ≤ k * (n - 1) := Nat.mul_le_mul_left k (by omega)
    have h2 : k * (n - 1) = k * (k - 1) + (n - k) * k := by
      calc
        k * (n - 1) = k * ((k - 1) + (n - k)) := by congr 1; omega
        _ = k * (k - 1) + (n - k) * k := by ring
    omega
  · rw [Nat.min_eq_right hrk]
    rcases eq_or_lt_of_le hrk with rfl | hlt
    · have h1 : 1 * r ≤ (n - r) * r := Nat.mul_le_mul_right r (by omega)
      have h2 : r * r = r * (r - 1) + 1 * r := by
        calc
          r * r = r * ((r - 1) + 1) := by congr 1; omega
          _ = r * (r - 1) + 1 * r := by ring
      omega
    · have h1 : k * r ≤ k * (k - 1) := Nat.mul_le_mul_left k (by omega)
      omega

/-- **Proposition 1 (graphical form, `arXiv:2410.18999v1`, Section 3, lines 268–270)**:
If `r < n` and `Even (n * r)`, then the constant sequence `fun _ : Fin n ↦ r` is graphical. -/
theorem isGraphical_const_of_lt_of_even_mul {n r : ℕ}
    (hr : r < n) (heven : Even (n * r)) :
    SimpleGraph.IsGraphical (fun _ : Fin n ↦ r) := by
  have hant : Antitone (fun _ : Fin n ↦ r) := fun _ _ _ ↦ le_rfl
  rw [erdos_gallai_iff hant]
  have hsum : (∑ _i : Fin n, r) = n * r := by
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hsum]
  exact ⟨heven, satisfiesErdosGallai_const hr⟩

/-- **Proposition 1 (`r ≤ n - 1` graphical form)**:
If `r ≤ n - 1` and `Even (n * r)`, then `fun _ : Fin n ↦ r` is graphical. -/
theorem isGraphical_const_of_le_pred_of_even_mul {n r : ℕ}
    (hr : r ≤ n - 1) (heven : Even (n * r)) :
    SimpleGraph.IsGraphical (fun _ : Fin n ↦ r) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨⊥, fun u ↦ Fin.elim0 u⟩
  · exact isGraphical_const_of_lt_of_even_mul (by omega) heven

/-- **Proposition 1 (`arXiv:2410.18999v1`, Section 3, lines 268–270)**:
For any `n r : ℕ` with `r < n` and `Even (n * r)`, there exists an `r`-regular simple graph on
`Fin n`. -/
theorem exists_isRegularOfDegree_of_lt_of_even_mul {n r : ℕ}
    (hr : r < n) (heven : Even (n * r)) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), G.IsRegularOfDegree r := by
  classical
  obtain ⟨G, hG⟩ := isGraphical_const_of_lt_of_even_mul hr heven
  exact ⟨G, inferInstance, (isRealization_iff_degree G (fun _ ↦ r)).mp hG⟩

/-- **Proposition 1 (`r ≤ n - 1` form, `arXiv:2410.18999v1`, Section 3, lines 268–270)**:
An $r$-regular simple graph on $n$ vertices can be constructed if $r \le n - 1$ and $nr$ is even. -/
theorem exists_isRegularOfDegree_of_le_pred_of_even_mul {n r : ℕ}
    (hr : r ≤ n - 1) (heven : Even (n * r)) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), G.IsRegularOfDegree r := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨⊥, inferInstance, fun u ↦ Fin.elim0 u⟩
  · exact exists_isRegularOfDegree_of_lt_of_even_mul (by omega) heven

/-! ### 2. Section 3 Constructive Apex-Saturation Realizations (lines 278–290, 369–373, 381–385) -/

/-- **Apex-saturated graph construction (`arXiv:2410.18999v1`, Section 3, lines 279–283, 369–370,
381–382)**:
Given a simple graph `H` on the middle `n - 2s` vertices, `apexSaturatedGraph H` is the simple graph
on `Fin n` in which:
- the first `s` vertices (`u.val < s`) are adjacent to all other vertices (`u ≠ v`),
- the middle `n - 2s` vertices (`s ≤ u.val < n - s`) induce `H` (in addition to their edges to the
  first `s` vertices), and
- the last `s` vertices (`n - s ≤ u.val`) are adjacent only to the first `s` vertices. -/
def apexSaturatedGraph {n s : ℕ} (H : SimpleGraph (Fin (n - 2 * s))) : SimpleGraph (Fin n) where
  Adj u v :=
    u ≠ v ∧
      (u.val < s ∨ v.val < s ∨
        ∃ (hu : s ≤ u.val ∧ u.val < n - s) (hv : s ≤ v.val ∧ v.val < n - s),
          H.Adj ⟨u.val - s, by omega⟩ ⟨v.val - s, by omega⟩)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨huv, h1 | h2 | ⟨hu, hv, hadj⟩⟩
    · exact ⟨huv.symm, Or.inr (Or.inl h1)⟩
    · exact ⟨huv.symm, Or.inl h2⟩
    · exact ⟨huv.symm, Or.inr (Or.inr ⟨hv, hu, hadj.symm⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem apexSaturatedGraph_adj {n s : ℕ} (H : SimpleGraph (Fin (n - 2 * s))) (u v : Fin n) :
    (apexSaturatedGraph H).Adj u v ↔
      u ≠ v ∧
        (u.val < s ∨ v.val < s ∨
          ∃ (hu : s ≤ u.val ∧ u.val < n - s) (hv : s ≤ v.val ∧ v.val < n - s),
            H.Adj ⟨u.val - s, by omega⟩ ⟨v.val - s, by omega⟩) := Iff.rfl

/-- **Reduced apex-saturated graph construction (`arXiv:2410.18999v1`, Section 3, lines 286–290,
372–373, 384–385)**:
Given a simple graph `H'` on the middle `n - 2s` vertices, `reducedApexSaturatedGraph H'` is the
simple graph on `Fin n` in which:
- the last `s` vertices (`n - s ≤ u.val`) are isolated (degree `0 = s - s`),
- among the first `n - s` vertices (`u.val < n - s`), the first `s` vertices (`u.val < s`) are
  adjacent to all other vertices in `{0, ..., n - s - 1}` (degree `n - s - 1 = (n - 1) - s`), and
- the middle `n - 2s` vertices (`s ≤ u.val < n - s`) induce `H'` in addition to their `s` edges to
  the first `s` vertices. -/
def reducedApexSaturatedGraph {n s : ℕ} (H' : SimpleGraph (Fin (n - 2 * s))) :
    SimpleGraph (Fin n) where
  Adj u v :=
    u ≠ v ∧ u.val < n - s ∧ v.val < n - s ∧
      (u.val < s ∨ v.val < s ∨
        ∃ (hu : s ≤ u.val ∧ u.val < n - s) (hv : s ≤ v.val ∧ v.val < n - s),
          H'.Adj ⟨u.val - s, by omega⟩ ⟨v.val - s, by omega⟩)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨huv, hu_lt, hv_lt, h1 | h2 | ⟨hu, hv, hadj⟩⟩
    · exact ⟨huv.symm, hv_lt, hu_lt, Or.inr (Or.inl h1)⟩
    · exact ⟨huv.symm, hv_lt, hu_lt, Or.inl h2⟩
    · exact ⟨huv.symm, hv_lt, hu_lt, Or.inr (Or.inr ⟨hv, hu, hadj.symm⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem reducedApexSaturatedGraph_adj {n s : ℕ} (H' : SimpleGraph (Fin (n - 2 * s)))
    (u v : Fin n) :
    (reducedApexSaturatedGraph H').Adj u v ↔
      u ≠ v ∧ u.val < n - s ∧ v.val < n - s ∧
        (u.val < s ∨ v.val < s ∨
          ∃ (hu : s ≤ u.val ∧ u.val < n - s) (hv : s ≤ v.val ∧ v.val < n - s),
            H'.Adj ⟨u.val - s, by omega⟩ ⟨v.val - s, by omega⟩) := Iff.rfl

/-- Degree formula for a middle vertex `s ≤ u.val < n - s` in `apexSaturatedGraph H`. -/
private theorem degree_apexSaturatedGraph_mid {n s : ℕ} (h2s : 2 * s ≤ n)
    (H : SimpleGraph (Fin (n - 2 * s))) [DecidableRel H.Adj]
    [DecidableRel (apexSaturatedGraph H).Adj]
    {u : Fin n} (hu1 : s ≤ u.val) (hu2 : u.val < n - s) :
    (apexSaturatedGraph H).degree u = s + H.degree ⟨u.val - s, by omega⟩ := by
  let uMid : Fin (n - 2 * s) := ⟨u.val - s, by omega⟩
  let A₂ : Finset (Fin n) := univ.filter (fun v : Fin n ↦ v.val < s)
  let M : Finset (Fin n) :=
    univ.filter (fun v : Fin n ↦
      ∃ hv : s ≤ v.val ∧ v.val < n - s, H.Adj uMid ⟨v.val - s, by omega⟩)
  have hnot_u : ¬ u.val < s := not_lt.mpr hu1
  have hunion : (apexSaturatedGraph H).neighborFinset u = A₂ ∪ M := by
    ext v
    simp only [mem_neighborFinset, apexSaturatedGraph_adj, mem_union, A₂, M, mem_filter, mem_univ,
      true_and, hnot_u, false_or]
    constructor
    · rintro ⟨-, hvs | ⟨_, hv, hadj⟩⟩
      · exact Or.inl hvs
      · exact Or.inr ⟨hv, hadj⟩
    · rintro (hvs | ⟨hv, hadj⟩)
      · refine ⟨fun h ↦ ?_, Or.inl hvs⟩
        have := congrArg Fin.val h; omega
      · refine ⟨fun h ↦ hadj.ne ?_, Or.inr ⟨⟨hu1, hu2⟩, hv, hadj⟩⟩
        ext; dsimp [uMid]; have := congrArg Fin.val h; omega
  have hdisj : Disjoint A₂ M := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [mem_filter] at hv1 hv2
    rcases hv2.2 with ⟨hv, -⟩
    omega
  have hcardA₂ : #A₂ = s := card_filter_val_lt (by omega)
  have hcardM : #M = H.degree uMid := by
    rw [← H.card_neighborFinset_eq_degree uMid]
    refine Finset.card_bij (fun v hv ↦ ⟨v.val - s, by
        rcases (mem_filter.mp hv).2 with ⟨hv', -⟩; omega⟩)
      (fun v hv ↦ by
        rcases (mem_filter.mp hv).2 with ⟨_, hadj⟩
        exact (H.mem_neighborFinset uMid _).mpr hadj)
      (fun v₁ hv₁ v₂ hv₂ heq ↦ by
        rcases (mem_filter.mp hv₁).2 with ⟨hv₁', -⟩
        rcases (mem_filter.mp hv₂).2 with ⟨hv₂', -⟩
        have hval := congrArg Fin.val heq
        dsimp at hval
        exact Fin.ext (by omega))
      (fun w hw ↦ by
        have hadj : H.Adj uMid w := (H.mem_neighborFinset uMid w).mp hw
        refine ⟨⟨w.val + s, by omega⟩, mem_filter.mpr ⟨mem_univ _, ⟨by dsimp; omega, ?_⟩⟩, ?_⟩
        · convert hadj
          dsimp; omega
        · ext; dsimp; omega)
  rw [← (apexSaturatedGraph H).card_neighborFinset_eq_degree, hunion,
    card_union_of_disjoint hdisj, hcardA₂, hcardM]

/-- **Constructive realization of `disconnectedSeq n s x` (`arXiv:2410.18999v1`, Section 3,
lines 279–283, 369–370, 381–382)**:
If `2 * s ≤ n`, `s ≤ x`, and `H` is an `(x - s)`-regular simple graph on `Fin (n - 2 * s)`, then
`apexSaturatedGraph H` realizes `disconnectedSeq n s x`. -/
theorem isRealization_apexSaturatedGraph {n s x : ℕ} (h2s : 2 * s ≤ n) (hsx : s ≤ x)
    {H : SimpleGraph (Fin (n - 2 * s))} (hH : IsRealization H (fun _ ↦ x - s)) :
    IsRealization (apexSaturatedGraph H) (disconnectedSeq n s x) := by
  classical
  have hHdeg := (isRealization_iff_degree H (fun _ ↦ x - s)).mp hH
  rw [isRealization_iff_degree]
  intro u
  by_cases hu1 : u.val < s
  · rw [disconnectedSeq_of_lt hu1]
    have hset : (apexSaturatedGraph H).neighborFinset u = univ.erase u := by
      ext v
      simp only [mem_neighborFinset, apexSaturatedGraph_adj, hu1, true_or, and_true, mem_erase,
        mem_univ, ne_comm]
    rw [← (apexSaturatedGraph H).card_neighborFinset_eq_degree, hset,
      card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin]
  · by_cases hu2 : u.val < n - s
    · have hus : s ≤ u.val := not_lt.mp hu1
      rw [disconnectedSeq_of_mid hus hu2,
        degree_apexSaturatedGraph_mid h2s H hus hu2, hHdeg ⟨u.val - s, by omega⟩]
      omega
    · have hun : n - s ≤ u.val := not_lt.mp hu2
      rw [disconnectedSeq_of_ge h2s hun]
      have hset :
          (apexSaturatedGraph H).neighborFinset u =
            univ.filter (fun v : Fin n ↦ v.val < s) := by
        ext v
        simp only [mem_neighborFinset, apexSaturatedGraph_adj, hu1, hu2, and_false,
          IsEmpty.exists_iff, or_false, false_or, mem_filter, mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun hvs ↦ ⟨fun h ↦ by have := congrArg Fin.val h; omega, hvs⟩⟩
      rw [← (apexSaturatedGraph H).card_neighborFinset_eq_degree, hset,
        card_filter_val_lt (by omega)]

/-- **Constructive realization of `disconnectedSeq n s x - s` (`arXiv:2410.18999v1`, Section 3,
lines 286–290, 372–373, 384–385)**:
If `2 * s ≤ n`, `2 * s ≤ x`, and `H'` is an `(x - 2 * s)`-regular simple graph on
`Fin (n - 2 * s)`, then `reducedApexSaturatedGraph H'` realizes
`fun i ↦ disconnectedSeq n s x i - s`. -/
theorem isRealization_reducedApexSaturatedGraph {n s x : ℕ} (h2s : 2 * s ≤ n) (h2sx : 2 * s ≤ x)
    {H' : SimpleGraph (Fin (n - 2 * s))} (hH' : IsRealization H' (fun _ ↦ x - 2 * s)) :
    IsRealization (reducedApexSaturatedGraph H') (fun i ↦ disconnectedSeq n s x i - s) := by
  classical
  have hH'deg := (isRealization_iff_degree H' (fun _ ↦ x - 2 * s)).mp hH'
  rw [isRealization_iff_degree]
  intro u
  by_cases hu1 : u.val < s
  · rw [disconnectedSeq_of_lt hu1]
    have hu_lt : u.val < n - s := by omega
    have hset :
        (reducedApexSaturatedGraph H').neighborFinset u =
          (univ.filter (fun v : Fin n ↦ v.val < n - s)).erase u := by
      ext v
      simp only [mem_neighborFinset, reducedApexSaturatedGraph_adj, hu1, hu_lt, true_or, true_and,
        and_true, mem_erase, mem_filter, mem_univ, ne_comm]
    have hu_mem : u ∈ univ.filter (fun v : Fin n ↦ v.val < n - s) :=
      mem_filter.mpr ⟨mem_univ u, hu_lt⟩
    rw [← (reducedApexSaturatedGraph H').card_neighborFinset_eq_degree, hset,
      card_erase_of_mem hu_mem, card_filter_val_lt (by omega)]
    omega
  · by_cases hu2 : u.val < n - s
    · have hus : s ≤ u.val := not_lt.mp hu1
      rw [disconnectedSeq_of_mid hus hu2]
      have hset :
          (reducedApexSaturatedGraph H').neighborFinset u =
            (apexSaturatedGraph H').neighborFinset u := by
        ext v
        simp only [mem_neighborFinset, reducedApexSaturatedGraph_adj, apexSaturatedGraph_adj, hu2,
          true_and]
        refine and_congr_right fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
        rcases h with h1 | h2 | ⟨_, hv, -⟩ <;> omega
      rw [← (reducedApexSaturatedGraph H').card_neighborFinset_eq_degree, hset,
        (apexSaturatedGraph H').card_neighborFinset_eq_degree,
        degree_apexSaturatedGraph_mid h2s H' hus hu2, hH'deg ⟨u.val - s, by omega⟩]
      omega
    · have hun : n - s ≤ u.val := not_lt.mp hu2
      rw [disconnectedSeq_of_ge h2s hun, Nat.sub_self]
      have hset : (reducedApexSaturatedGraph H').neighborFinset u = ∅ := by
        ext v
        simp [mem_neighborFinset, reducedApexSaturatedGraph_adj, hu2]
      rw [← (reducedApexSaturatedGraph H').card_neighborFinset_eq_degree, hset, card_empty]

/-- **Section 3 Graphicness of `disconnectedSeq n s x`**:
If `2 * s < n`, `s ≤ x`, `x ≤ n - s - 1`, and `Even ((n - 2 * s) * (x - s))`, then
`disconnectedSeq n s x` is graphical. -/
theorem isGraphical_disconnectedSeq {n s x : ℕ}
    (h2s : 2 * s < n) (hsx : s ≤ x) (hxn : x ≤ n - s - 1)
    (heven : Even ((n - 2 * s) * (x - s))) :
    SimpleGraph.IsGraphical (disconnectedSeq n s x) := by
  obtain ⟨H, hH⟩ := isGraphical_const_of_lt_of_even_mul (n := n - 2 * s) (r := x - s)
    (by omega) heven
  exact ⟨apexSaturatedGraph H, isRealization_apexSaturatedGraph (by omega) hsx hH⟩

/-- **Section 3 Graphicness of `disconnectedSeq n s x - s`**:
If `1 ≤ s`, `2 * s < n`, `2 * s ≤ x`, `x ≤ n - s - 1`, and `Even ((n - 2 * s) * (x - 2 * s))`, then
`fun i ↦ disconnectedSeq n s x i - s` is graphical. -/
theorem isGraphical_disconnectedSeq_sub {n s x : ℕ}
    (hs : 1 ≤ s) (h2s : 2 * s < n) (h2sx : 2 * s ≤ x) (hxn : x ≤ n - s - 1)
    (heven : Even ((n - 2 * s) * (x - 2 * s))) :
    SimpleGraph.IsGraphical (fun i ↦ disconnectedSeq n s x i - s) := by
  obtain ⟨H', hH'⟩ := isGraphical_const_of_lt_of_even_mul (n := n - 2 * s) (r := x - 2 * s)
    (by omega) heven
  exact ⟨reducedApexSaturatedGraph H', isRealization_reducedApexSaturatedGraph (by omega) h2sx hH'⟩

/-! ### 3. Subsections 3.1–3.3 Claims ($k = 2, 3, s$) and Algorithm 3 -/

/-- When `2 * s ≤ n` and `s ≤ x`, every entry of `disconnectedSeq n s x` is at least `s`. -/
theorem le_disconnectedSeq {n s x : ℕ} (h2s : 2 * s ≤ n) (hsx : s ≤ x) (i : Fin n) :
    s ≤ disconnectedSeq n s x i := by
  by_cases hi1 : i.val < s
  · rw [disconnectedSeq_of_lt hi1]
    omega
  · by_cases hi2 : i.val < n - s
    · rw [disconnectedSeq_of_mid (not_lt.mp hi1) hi2]
      exact hsx
    · rw [disconnectedSeq_of_ge h2s (not_lt.mp hi2)]

/-- **Section 3 Master Disconnected $s$-Factor Theorem (`arXiv:2410.18999v1`, Section 3)**:
If `1 ≤ s`, `2 * s < n`, `2 * s ≤ x`, `x ≤ n - s - 1`, and both `(n - 2 * s) * (x - s)` and
`(n - 2 * s) * (x - 2 * s)` are even, then `disconnectedSeq n s x` is an $s$-factorable graphic
sequence with no connected $s$-factors. -/
theorem disconnectedSeq_isKFactorable_and_no_connected_kFactor {n s x : ℕ}
    (hs : 1 ≤ s) (h2s : 2 * s < n) (h2sx : 2 * s ≤ x) (hxn : x ≤ n - s - 1)
    (heven1 : Even ((n - 2 * s) * (x - s)))
    (heven2 : Even ((n - 2 * s) * (x - 2 * s))) :
    IsKFactorableSequence (disconnectedSeq n s x) s ∧
      ¬ HasConnectedKFactor (disconnectedSeq n s x) s := by
  have hd : SimpleGraph.IsGraphical (disconnectedSeq n s x) :=
    isGraphical_disconnectedSeq h2s (by omega) hxn heven1
  have hsub : SimpleGraph.IsGraphical (fun i ↦ disconnectedSeq n s x i - s) :=
    isGraphical_disconnectedSeq_sub hs h2s h2sx hxn heven2
  have hfac : IsKFactorableSequence (disconnectedSeq n s x) s :=
    (isKFactorableSequence_iff_isGraphical_sub hd).mpr
      ⟨le_disconnectedSeq (by omega) (by omega), hsub⟩
  have hno : ¬ HasConnectedKFactor (disconnectedSeq n s x) s :=
    not_hasConnectedKFactor_of_not_raoInequalityAt hs h2s
      (not_raoInequalityAt_disconnectedSeq hs h2s)
  exact ⟨hfac, hno⟩

/-- **Subsection 3.1 Claim (`arXiv:2410.18999v1`, Case $k = 2$, lines 274–276)**:
Assume `(n - 4) * x` is even. For `4 ≤ x ≤ n - 3`, the sequences
`d = (n - 1, n - 1, x, ..., x, 2, 2)` (`disconnectedSeq n 2 x`) are 2-factorable graphic sequences
with no connected 2-factors. -/
theorem claim_case_k_eq_two {n x : ℕ}
    (heven : Even ((n - 4) * x)) (hx1 : 4 ≤ x) (hx2 : x ≤ n - 3) :
    IsKFactorableSequence (disconnectedSeq n 2 x) 2 ∧
      ¬ HasConnectedKFactor (disconnectedSeq n 2 x) 2 := by
  have h1 : (n - 4) * x = (n - 2 * 2) * (x - 2) + (n - 4) * 2 := by
    change (n - 4) * x = (n - 4) * (x - 2) + (n - 4) * 2
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  have heven1 : Even ((n - 2 * 2) * (x - 2)) :=
    (Nat.even_add.mp (h1 ▸ heven)).mpr ⟨n - 4, by ring⟩
  have h2 : (n - 4) * x = (n - 2 * 2) * (x - 2 * 2) + (n - 4) * 4 := by
    change (n - 4) * x = (n - 4) * (x - 4) + (n - 4) * 4
    rw [← Nat.mul_add, Nat.sub_add_cancel hx1]
  have heven2 : Even ((n - 2 * 2) * (x - 2 * 2)) :=
    (Nat.even_add.mp (h2 ▸ heven)).mpr ⟨2 * (n - 4), by ring⟩
  exact disconnectedSeq_isKFactorable_and_no_connected_kFactor
    (by decide) (by omega) hx1 hx2 heven1 heven2

/-- **Subsection 3.3 Claim 2 (`arXiv:2410.18999v1`, Case $k = s$, lines 377–379)**:
Let `n` be even, `1 ≤ s`, and `2 * s ≤ x ≤ n - s - 1`. Then the sequences
`d = (n - 1, ..., n - 1, x, ..., x, s, ..., s)` (`disconnectedSeq n s x`) are $s$-factorable
graphic sequences with no connected $s$-factors. -/
theorem claim2_case_k_eq_s {n s x : ℕ}
    (heven : Even n) (hs : 1 ≤ s) (h2sx : 2 * s ≤ x) (hxn : x ≤ n - s - 1) :
    IsKFactorableSequence (disconnectedSeq n s x) s ∧
      ¬ HasConnectedKFactor (disconnectedSeq n s x) s := by
  have h2s : 2 * s < n := by omega
  rcases heven with ⟨m, hm⟩
  have heven_n2s : Even (n - 2 * s) := ⟨m - s, by omega⟩
  exact disconnectedSeq_isKFactorable_and_no_connected_kFactor hs h2s h2sx hxn
    (heven_n2s.mul_right (x - s)) (heven_n2s.mul_right (x - 2 * s))

/-- **Subsection 3.2 Claim 1 (`arXiv:2410.18999v1`, Case $k = 3$, lines 365–367)**:
Let `n` be even and `2 * 3 ≤ x ≤ n - 4`. Then the sequences
`d = (n - 1, n - 1, n - 1, x, ..., x, 3, 3, 3)` (`disconnectedSeq n 3 x`) are 3-factorable graphic
sequences with no connected 3-factors. -/
theorem claim1_case_k_eq_three {n x : ℕ}
    (heven : Even n) (hx1 : 6 ≤ x) (hx2 : x ≤ n - 4) :
    IsKFactorableSequence (disconnectedSeq n 3 x) 3 ∧
      ¬ HasConnectedKFactor (disconnectedSeq n 3 x) 3 :=
  claim2_case_k_eq_s heven (by decide) hx1 hx2

/-- **Algorithm 3 Range and Soundness Theorem (`arXiv:2410.18999v1`, Section 3.3, lines 389–408)**:
Under the Algorithm 3 input condition `1 ≤ k` and `3 * k + 1 ≤ n` with `Even n`:
1. `2 * k < n` (`k < n / 2`),
2. the random choice range `Finset.Icc (2 * k) (n - k - 1)` is nonempty (`2 * k ≤ n - k - 1`), and
3. every `x ∈ Finset.Icc (2 * k) (n - k - 1)` produces a $k$-factorable graphic sequence
   `disconnectedSeq n k x` with no connected $k$-factors. -/
theorem algorithm3_range_and_soundness {n k : ℕ}
    (heven : Even n) (hk : 1 ≤ k) (hn : 3 * k + 1 ≤ n) :
    2 * k < n ∧ (Finset.Icc (2 * k) (n - k - 1)).Nonempty ∧
      ∀ x ∈ Finset.Icc (2 * k) (n - k - 1),
        IsKFactorableSequence (disconnectedSeq n k x) k ∧
          ¬ HasConnectedKFactor (disconnectedSeq n k x) k := by
  refine ⟨by omega, Finset.nonempty_Icc.mpr (by omega), fun x hx ↦ ?_⟩
  rw [Finset.mem_Icc] at hx
  exact claim2_case_k_eq_s heven hk hx.1 hx.2

/-! ### 4. Concrete Examples: Figures 5–9 (`n = 16`, `n = 10`) and Example 1 (`ex1Seq`) -/

/-- Decidable filter characterization of `IsRealization` for finite graph verification. -/
private theorem isRealization_iff_card_filter {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (d : Fin n → ℕ) :
    IsRealization G d ↔ ∀ i : Fin n, #(univ.filter (fun j : Fin n ↦ G.Adj i j)) = d i := by
  rw [isRealization_iff_degree]
  refine forall_congr' fun i ↦ ?_
  rw [← G.card_neighborFinset_eq_degree]
  have h : G.neighborFinset i = univ.filter (fun j : Fin n ↦ G.Adj i j) := by
    ext j; simp [mem_neighborFinset]
  rw [h]

/-- Decidable filter characterization of `SimpleGraph.IsKFactor` for finite graph verification. -/
private theorem isKFactor_iff_card_filter {n : ℕ} (G F : SimpleGraph (Fin n))
    [DecidableRel F.Adj] (k : ℕ) :
    G.IsKFactor F k ↔
      (∀ u v : Fin n, F.Adj u v → G.Adj u v) ∧
      (∀ i : Fin n, #(univ.filter (fun j : Fin n ↦ F.Adj i j)) = k) := by
  rw [isKFactor_iff_isRegularOfDegree, IsRegularOfDegree]
  refine and_congr Iff.rfl (forall_congr' fun i ↦ ?_)
  rw [← F.card_neighborFinset_eq_degree]
  have h : F.neighborFinset i = univ.filter (fun j : Fin n ↦ F.Adj i j) := by
    ext j; simp [mem_neighborFinset]
  rw [h]

/-- **Section 3.1 Worked Example (`arXiv:2410.18999v1`, lines 292–320, Figures 5–7)**:
The 16-vertex sequence `d = (15, 15, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 2, 2)`
(`disconnectedSeq 16 2 6`) and its reduced sequence `d - 2` are graphical, and `d` is 2-factorable
with no connected 2-factors. -/
theorem disconnectedSeq_16_2_6_isKFactorable_and_no_connected :
    SimpleGraph.IsGraphical (disconnectedSeq 16 2 6) ∧
      SimpleGraph.IsGraphical (fun i : Fin 16 ↦ disconnectedSeq 16 2 6 i - 2) ∧
      IsKFactorableSequence (disconnectedSeq 16 2 6) 2 ∧
      ¬ HasConnectedKFactor (disconnectedSeq 16 2 6) 2 := by
  have hclaim := claim_case_k_eq_two (n := 16) (x := 6) (by decide) (by decide) (by decide)
  exact ⟨hclaim.1.isGraphical, (hclaim.1.le_and_isGraphical_sub).2, hclaim.1, hclaim.2⟩

/-- **Figure 8 Realization (`arXiv:2410.18999v1`, Section 3.1, lines 330–355 & Fig. 8)**:
The graphic realization of `d = (9, 9, 9, 6, 6, 6, 6, 3, 3, 3)` (`disconnectedSeq 10 3 6`) on
`Fin 10`, where `A₂ = {0, 1, 2}` is complete and joined to all of `{3, ..., 9}`,
`C₂ = {3, 4, 5, 6}` is a $K_4$ clique, and `A₁ = {7, 8, 9}` is an independent set with no edges to
`C₂`. -/
def fig8Graph : SimpleGraph (Fin 10) where
  Adj u v :=
    (u != v &&
      (u.val < 3 || v.val < 3 || (3 ≤ u.val && u.val < 7 && 3 ≤ v.val && v.val < 7))) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelFig8GraphAdj : DecidableRel fig8Graph.Adj :=
  fun u v ↦ by dsimp [fig8Graph]; infer_instance

/-- **Figure 9 Disconnected 2-Factor (`arXiv:2410.18999v1`, Section 3.1, lines 330–355 & Fig. 9)**:
The 2-factor of `fig8Graph` consisting of two disjoint cycles: the 6-cycle
`0 - 8 - 2 - 7 - 1 - 9 - 0` on `C₁ = {0, 1, 2, 7, 8, 9}` and the 4-cycle `3 - 4 - 5 - 6 - 3` on
`C₂ = {3, 4, 5, 6}`. -/
def fig9Factor : SimpleGraph (Fin 10) where
  Adj u v :=
    ((u == 0 && v == 8) || (u == 8 && v == 0) || (u == 8 && v == 2) || (u == 2 && v == 8) ||
     (u == 2 && v == 7) || (u == 7 && v == 2) || (u == 7 && v == 1) || (u == 1 && v == 7) ||
     (u == 1 && v == 9) || (u == 9 && v == 1) || (u == 9 && v == 0) || (u == 0 && v == 9) ||
     (u == 3 && v == 4) || (u == 4 && v == 3) || (u == 4 && v == 5) || (u == 5 && v == 4) ||
     (u == 5 && v == 6) || (u == 6 && v == 5) || (u == 6 && v == 3) || (u == 3 && v == 6)) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelFig9FactorAdj : DecidableRel fig9Factor.Adj :=
  fun u v ↦ by dsimp [fig9Factor]; infer_instance

/-- `fig8Graph` realizes `disconnectedSeq 10 3 6 = (9, 9, 9, 6, 6, 6, 6, 3, 3, 3)` (Figure 8). -/
theorem isRealization_fig8Graph : IsRealization fig8Graph (disconnectedSeq 10 3 6) := by
  rw [isRealization_iff_card_filter]
  decide

/-- `fig9Factor` is a disconnected 2-factor of `fig8Graph` (Figure 9). -/
theorem isKFactor_and_not_connected_fig9Factor :
    fig8Graph.IsKFactor fig9Factor 2 ∧ ¬ fig9Factor.Connected := by
  refine ⟨by rw [isKFactor_iff_card_filter]; decide, ?_⟩
  have hclosed : ∀ x ∈ ({3, 4, 5, 6} : Finset (Fin 10)), ∀ y,
      fig9Factor.Adj x y → y ∈ ({3, 4, 5, 6} : Finset (Fin 10)) := by decide
  exact not_connected_of_closed_subset hclosed (u := 3) (v := 0) (by decide) (by decide)

/-- **Two-component domination $C_1 \to C_2$ in Figure 8 (`arXiv:2410.18999v1`, lines 350–355)**:
In `fig8Graph`, the component vertex set `C₁ = {0, 1, 2, 7, 8, 9}` dominates `C₂ = {3, 4, 5, 6}`
via `A₁ = {7, 8, 9}` and `A₂ = {0, 1, 2}`. -/
theorem componentDominates_fig8Graph :
    ComponentDominates fig8Graph {0, 1, 2, 7, 8, 9} {3, 4, 5, 6} :=
  ⟨{7, 8, 9}, {0, 1, 2}, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-- **Figures 8–9 Summary (`arXiv:2410.18999v1`, lines 327–355)**:
The sequence `d = (9, 9, 9, 6, 6, 6, 6, 3, 3, 3)` (`disconnectedSeq 10 3 6`) is 2-factorable
(witnessed by `fig8Graph` and `fig9Factor`) and has no connected 2-factors (and by Claim 1 is also
3-factorable with no connected 3-factors). -/
theorem disconnectedSeq_10_3_6_isKFactorable_and_no_connected :
    IsKFactorableSequence (disconnectedSeq 10 3 6) 2 ∧
      ¬ HasConnectedKFactor (disconnectedSeq 10 3 6) 2 ∧
      IsKFactorableSequence (disconnectedSeq 10 3 6) 3 ∧
      ¬ HasConnectedKFactor (disconnectedSeq 10 3 6) 3 := by
  refine ⟨⟨fig8Graph, fig9Factor, isRealization_fig8Graph,
    isKFactor_and_not_connected_fig9Factor.1⟩,
    not_hasConnectedKFactor_of_not_raoInequalityAt (s := 3) (by decide) (by decide)
      (not_raoInequalityAt_disconnectedSeq (by decide) (by decide)),
    claim1_case_k_eq_three (by decide) (by decide) (by decide)⟩

/-- Graphic realization of `d = (9, 9, 9, 5, 5, 5, 5, 3, 3, 3)` (`disconnectedSeq 10 3 5`,
`arXiv:2410.18999v1`, line 327), obtained from `fig8Graph` by replacing the $K_4$ on `{3, 4, 5, 6}`
with the 4-cycle `3 - 4 - 5 - 6 - 3`. -/
def fig8SubGraph : SimpleGraph (Fin 10) where
  Adj u v :=
    (u != v &&
      (u.val < 3 || v.val < 3 ||
       (u == 3 && v == 4) || (u == 4 && v == 3) || (u == 4 && v == 5) || (u == 5 && v == 4) ||
       (u == 5 && v == 6) || (u == 6 && v == 5) || (u == 6 && v == 3) || (u == 3 && v == 6))) =
      true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelFig8SubGraphAdj : DecidableRel fig8SubGraph.Adj :=
  fun u v ↦ by dsimp [fig8SubGraph]; infer_instance

/-- **Second $n = 10, s = 3$ Example (`arXiv:2410.18999v1`, Section 3.1, line 327)**:
The sequence `d = (9, 9, 9, 5, 5, 5, 5, 3, 3, 3)` (`disconnectedSeq 10 3 5`) is 2-factorable
(realized by `fig8SubGraph` with disconnected 2-factor `fig9Factor`) and has no connected
2-factors. -/
theorem disconnectedSeq_10_3_5_isKFactorable_and_no_connected :
    IsRealization fig8SubGraph (disconnectedSeq 10 3 5) ∧
      fig8SubGraph.IsKFactor fig9Factor 2 ∧
      IsKFactorableSequence (disconnectedSeq 10 3 5) 2 ∧
      ¬ HasConnectedKFactor (disconnectedSeq 10 3 5) 2 := by
  have hreal : IsRealization fig8SubGraph (disconnectedSeq 10 3 5) := by
    rw [isRealization_iff_card_filter]; decide
  have hfac : fig8SubGraph.IsKFactor fig9Factor 2 := by
    rw [isKFactor_iff_card_filter]; decide
  exact ⟨hreal, hfac, ⟨fig8SubGraph, fig9Factor, hreal, hfac⟩,
    not_hasConnectedKFactor_of_not_raoInequalityAt (s := 3) (by decide) (by decide)
      (not_raoInequalityAt_disconnectedSeq (by decide) (by decide))⟩

/-- **Example 1 3-Factorability (`arXiv:2410.18999v1`, Section 2, lines 149–162 & Fig. 2)**:
The 18-vertex sequence `ex1Seq = (10, 10, 10, 10, 9, 9, 9, 9, 8, 8, 8, 8, 7, 7, 7, 7, 6, 4)`
generated by Algorithm 1 for $k = 3$ is graphical, has `ex1Seq - 3` graphical, is 3-factorable
(`IsKFactorableSequence ex1Seq 3`), and satisfies all Rao–Rao inequalities. -/
theorem isKFactorableSequence_ex1Seq :
    SimpleGraph.IsGraphical ex1Seq ∧
      SimpleGraph.IsGraphical (fun i : Fin 18 ↦ ex1Seq i - 3) ∧
      IsKFactorableSequence ex1Seq 3 ∧
      SatisfiesRaoInequalities ex1Seq := by
  obtain ⟨hK, hzv, heven, _, hegi_sub, hrao⟩ := inClassK_and_satisfiesRaoInequalities_ex1Seq
  have hd : SimpleGraph.IsGraphical ex1Seq :=
    zverovich_zverovich_isGraphical hK heven hzv
  have hant_sub : Antitone (fun i : Fin 18 ↦ ex1Seq i - 3) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> revert hij <;> decide
  have heven_sub : Even (∑ i : Fin 18, (ex1Seq i - 3)) := by decide
  have hsub : SimpleGraph.IsGraphical (fun i : Fin 18 ↦ ex1Seq i - 3) :=
    isGraphical_of_satisfiesErdosGallai hant_sub heven_sub hegi_sub
  have hkle : ∀ i : Fin 18, 3 ≤ ex1Seq i := fun i ↦ (hK.2.2.2 i).1
  exact ⟨hd, hsub, (isKFactorableSequence_iff_isGraphical_sub hd).mpr ⟨hkle, hsub⟩, hrao⟩

end Papers.arxiv_2410_18999
