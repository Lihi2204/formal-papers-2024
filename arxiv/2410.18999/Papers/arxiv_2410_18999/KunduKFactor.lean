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

public import Papers.arxiv_2410_18999.Defs

/-!
# Kundu's $k$-Factor Theorem, Chen's Edge-Switching Algorithm, and Complexity (`arXiv:2410.18999v1`)

This module formalizes Theorem 2 (Kundu's $(k_1, \dots, k_n)$-factor theorem), Conjecture 1
(the Rao–Rao / Kundu $k$-factorable degree-sequence characterization), Chen's constructive
superposition edge-switching proof from Section 4 (following Seacrest's thesis exposition),
the worked six-vertex trace from Figures 10–14, and the $O(n^2 + mn)$ complexity analysis from
Section 5 of Mukhopadhyay, John, and Sarweh (`arXiv:2410.18999v1`):

1. **Section 4 superposition multiplicity and edge-switching reduction (lines 447–468)**:
   - `superpositionMult` and its degree sum identity `sum_superpositionMult_erase`,
   - existence of a non-neighbor `x` of `v` whenever `{u, v}` is a multiedge in `A ⊔ B`
     (`exists_superpositionMult_eq_zero`),
   - existence of a switching partner `y ∉ {u, v, x}` with strictly larger multiplicity at `x`
     than at `u` (`exists_superpositionMult_lt`),
   - strict reduction of `#(A ⊓ B).edgeFinset` via a degree-preserving two-edge switch
     `SimpleGraph.edgeSwitch` in either `A` or `B` (`exists_edgeSwitch_card_inf_lt`).
2. **Theorem 2 and Conjecture 1 (Section 1, lines 72–83)**:
   - packing existence `arePackable_sub_complementSeq`,
   - **Theorem 2 (`kundu_seqFactor_theorem`)**: existence of a realization containing a
     $(k_1, \dots, k_n)$-factor whenever $d$ and $d - \kappa$ are graphical with
     $k \le \kappa_i \le k + 1$,
   - **Conjecture 1 (`isKFactorableSequence_iff_isGraphical_sub`)**: a graphical sequence $d$ is
     $k$-factorable if and only if $k \le d_i$ for all $i$ and $d - k$ is graphical.
3. **Section 4 worked example (Figures 10–14) and Section 5 complexity bound**:
   - concrete trace on $\pi = (3, 3, 3, 3, 2, 2)$ with $k = 1$ (`sec4GraphA₀`, `sec4GraphB₀`,
     `sec4GraphB₁`, `sec4GraphA₁`) producing the $1$-factor `sec4GraphB₁ᶜ \ sec4GraphA₁`,
   - Section 5 work count `chenAlgorithmWork n m = n ^ 2 + m * n` and upper bounds.
-/

@[expose] public section

namespace Papers.arxiv_2410_18999

open Finset SimpleGraph

/-! ### 1. Section 4: Superposition Multiplicity and Chen's Edge-Switching Reduction -/

/-- The **superposition edge multiplicity** of `{u, v}` in the multigraph union of two simple
graphs `A, B : SimpleGraph (Fin n)` (`arXiv:2410.18999v1`, Section 4, lines 432–460). -/
def superpositionMult {n : ℕ} (A B : SimpleGraph (Fin n))
    [DecidableRel A.Adj] [DecidableRel B.Adj] (u v : Fin n) : ℕ :=
  (if A.Adj u v then 1 else 0) + (if B.Adj u v then 1 else 0)

theorem superpositionMult_def {n : ℕ} (A B : SimpleGraph (Fin n))
    [DecidableRel A.Adj] [DecidableRel B.Adj] (u v : Fin n) :
    superpositionMult A B u v =
      (if A.Adj u v then 1 else 0) + (if B.Adj u v then 1 else 0) := rfl

theorem superpositionMult_comm {n : ℕ} (A B : SimpleGraph (Fin n))
    [DecidableRel A.Adj] [DecidableRel B.Adj] (u v : Fin n) :
    superpositionMult A B u v = superpositionMult A B v u := by
  simp only [superpositionMult, A.adj_comm, B.adj_comm]

@[simp]
theorem superpositionMult_self {n : ℕ} (A B : SimpleGraph (Fin n))
    [DecidableRel A.Adj] [DecidableRel B.Adj] (u : Fin n) :
    superpositionMult A B u u = 0 := by
  simp [superpositionMult]

theorem superpositionMult_le_two {n : ℕ} (A B : SimpleGraph (Fin n))
    [DecidableRel A.Adj] [DecidableRel B.Adj] (u v : Fin n) :
    superpositionMult A B u v ≤ 2 := by
  dsimp [superpositionMult]
  split_ifs <;> omega

@[simp]
theorem superpositionMult_eq_zero_iff {n : ℕ} (A B : SimpleGraph (Fin n))
    [DecidableRel A.Adj] [DecidableRel B.Adj] (u v : Fin n) :
    superpositionMult A B u v = 0 ↔ ¬ A.Adj u v ∧ ¬ B.Adj u v := by
  dsimp [superpositionMult]
  split_ifs <;> simp_all

@[simp]
theorem superpositionMult_eq_two_iff {n : ℕ} (A B : SimpleGraph (Fin n))
    [DecidableRel A.Adj] [DecidableRel B.Adj] (u v : Fin n) :
    superpositionMult A B u v = 2 ↔ A.Adj u v ∧ B.Adj u v := by
  dsimp [superpositionMult]
  split_ifs <;> simp_all

private lemma sum_ite_adj_erase {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (z : Fin n) :
    ∑ w ∈ univ.erase z, (if G.Adj z w then 1 else 0) = G.degree z := by
  have hadd :
      (∑ w ∈ univ.erase z, (if G.Adj z w then 1 else 0)) + (if G.Adj z z then 1 else 0) =
        ∑ w ∈ univ, (if G.Adj z w then 1 else 0) :=
    Finset.sum_erase_add univ (fun w ↦ if G.Adj z w then 1 else 0) (mem_univ z)
  have hnot : ¬ G.Adj z z := G.loopless.irrefl z
  simp only [hnot, ↓reduceIte, add_zero] at hadd
  rw [hadd, ← Finset.card_filter, ← G.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [mem_neighborFinset]

/-- The sum of superposition multiplicities incident to a vertex `z` equals the sum of its degrees
in `A` and `B`. -/
theorem sum_superpositionMult_erase {n : ℕ} (A B : SimpleGraph (Fin n))
    [DecidableRel A.Adj] [DecidableRel B.Adj] (z : Fin n) :
    ∑ w ∈ univ.erase z, superpositionMult A B z w = A.degree z + B.degree z := by
  simp only [superpositionMult, Finset.sum_add_distrib, sum_ite_adj_erase]

/-- When `A` realizes `d - κ` and `B` realizes `complementSeq d` (`n - 1 - d`), every vertex `z`
has total superposition degree `n - 1 - κ z` (`arXiv:2410.18999v1`, Section 4, lines 449–455). -/
theorem sum_superpositionMult_erase_eq {n : ℕ}
    {A B : SimpleGraph (Fin n)} [DecidableRel A.Adj] [DecidableRel B.Adj]
    {d κ : Fin n → ℕ} (hkle : ∀ i, κ i ≤ d i) (hdlt : ∀ i, d i < n)
    (hA : IsRealization A (fun i ↦ d i - κ i))
    (hB : IsRealization B (complementSeq d)) (z : Fin n) :
    ∑ w ∈ univ.erase z, superpositionMult A B z w = n - 1 - κ z := by
  have hAz : A.degree z = d z - κ z := ((isRealization_iff_degree A _).mp hA) z
  have hBz : B.degree z = n - 1 - d z := ((isRealization_iff_degree B _).mp hB) z
  have h1 := hkle z
  have h2 := hdlt z
  rw [sum_superpositionMult_erase, hAz, hBz]
  omega

/-- **Section 4 Remark, Step 1 (lines 447–450 & 461–463)**: If `A` realizes `d - κ`, `B` realizes
`complementSeq d`, and `{u, v}` is a multiedge (`A.Adj u v ∧ B.Adj u v`), then there exists a
vertex `x ∉ {u, v}` adjacent to `v` in neither `A` nor `B` (`superpositionMult A B v x = 0`). -/
theorem exists_superpositionMult_eq_zero {n : ℕ}
    {A B : SimpleGraph (Fin n)} [DecidableRel A.Adj] [DecidableRel B.Adj]
    {d κ : Fin n → ℕ} (hkle : ∀ i, κ i ≤ d i) (hdlt : ∀ i, d i < n)
    (hA : IsRealization A (fun i ↦ d i - κ i))
    (hB : IsRealization B (complementSeq d))
    {u v : Fin n} (hAuv : A.Adj u v) (hBuv : B.Adj u v) :
    ∃ x : Fin n, x ≠ u ∧ x ≠ v ∧ ¬ A.Adj v x ∧ ¬ B.Adj v x ∧
      superpositionMult A B v x = 0 := by
  have huv : u ≠ v := hAuv.ne
  have hu_mem : u ∈ univ.erase v := mem_erase.mpr ⟨huv, mem_univ u⟩
  have hsum_v := sum_superpositionMult_erase_eq hkle hdlt hA hB v
  have hsplit :=
    Finset.sum_erase_add (univ.erase v) (fun w ↦ superpositionMult A B v w) hu_mem
  have hvu2 : superpositionMult A B v u = 2 :=
    (superpositionMult_eq_two_iff A B v u).mpr ⟨hAuv.symm, hBuv.symm⟩
  rw [hvu2, hsum_v] at hsplit
  have hcard1 : #(univ.erase v) = n - 1 := by
    rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
  have hcard2 : #((univ.erase v).erase u) = n - 2 := by
    rw [card_erase_of_mem hu_mem, hcard1]
    omega
  have hlt :
      ∑ w ∈ (univ.erase v).erase u, superpositionMult A B v w <
        ∑ _w ∈ (univ.erase v).erase u, 1 := by
    rw [sum_const, smul_eq_mul, mul_one, hcard2]
    omega
  obtain ⟨x, hx_mem, hx_lt⟩ := Finset.exists_lt_of_sum_lt hlt
  have hxu : x ≠ u := (mem_erase.mp hx_mem).1
  have hxv : x ≠ v := (mem_erase.mp (mem_erase.mp hx_mem).2).1
  have hx0 : superpositionMult A B v x = 0 := Nat.lt_one_iff.mp hx_lt
  obtain ⟨hnA, hnB⟩ := (superpositionMult_eq_zero_iff A B v x).mp hx0
  exact ⟨x, hxu, hxv, hnA, hnB, hx0⟩

/-- **Section 4 Remark, Step 2 (lines 451–455 & 463–467)**: If `{u, v}` is a multiedge in `A ⊔ B`
and `x ∉ {u, v}` is joined to `v` in neither `A` nor `B`, then since `k ≤ κ i ≤ k + 1` for all `i`,
there exists a vertex `y ∉ {u, v, x}` with `superpositionMult A B u y < superpositionMult A B x y`
(so either `x` is joined to `y` by `1` edge and `u` by `0`, or `x` is joined to `y` by `2` edges
and `u` by at most `1`). -/
theorem exists_superpositionMult_lt {n k : ℕ}
    {A B : SimpleGraph (Fin n)} [DecidableRel A.Adj] [DecidableRel B.Adj]
    {d κ : Fin n → ℕ} (hkle : ∀ i, κ i ≤ d i) (hdlt : ∀ i, d i < n)
    (hkbounds : ∀ i, k ≤ κ i ∧ κ i ≤ k + 1)
    (hA : IsRealization A (fun i ↦ d i - κ i))
    (hB : IsRealization B (complementSeq d))
    {u v x : Fin n} (hAuv : A.Adj u v) (hBuv : B.Adj u v)
    (hxu : x ≠ u) (hxv : x ≠ v) (hnAvx : ¬ A.Adj v x) (hnBvx : ¬ B.Adj v x) :
    ∃ y : Fin n, y ≠ u ∧ y ≠ v ∧ y ≠ x ∧
      superpositionMult A B u y < superpositionMult A B x y ∧
      ((superpositionMult A B x y = 1 ∧ superpositionMult A B u y = 0) ∨
        (superpositionMult A B x y = 2 ∧ superpositionMult A B u y ≤ 1)) := by
  have huv : u ≠ v := hAuv.ne
  let R : Finset (Fin n) := ((univ.erase u).erase v).erase x
  have hv_eu : v ∈ univ.erase u := mem_erase.mpr ⟨huv.symm, mem_univ v⟩
  have hx_euv : x ∈ (univ.erase u).erase v :=
    mem_erase.mpr ⟨hxv, mem_erase.mpr ⟨hxu, mem_univ x⟩⟩
  have hsum_u := sum_superpositionMult_erase_eq hkle hdlt hA hB u
  have hu1 :=
    Finset.sum_erase_add (univ.erase u) (fun w ↦ superpositionMult A B u w) hv_eu
  have hu2 :=
    Finset.sum_erase_add ((univ.erase u).erase v) (fun w ↦ superpositionMult A B u w) hx_euv
  have huv2 : superpositionMult A B u v = 2 :=
    (superpositionMult_eq_two_iff A B u v).mpr ⟨hAuv, hBuv⟩
  change (∑ y ∈ R, superpositionMult A B u y) + superpositionMult A B u x = _ at hu2
  have hu_eq :
      (∑ y ∈ R, superpositionMult A B u y) + superpositionMult A B u x + 2 = n - 1 - κ u := by
    omega
  have hv_ex : v ∈ univ.erase x := mem_erase.mpr ⟨hxv.symm, mem_univ v⟩
  have hu_exv : u ∈ (univ.erase x).erase v :=
    mem_erase.mpr ⟨huv, mem_erase.mpr ⟨hxu.symm, mem_univ u⟩⟩
  have hR_eq : ((univ.erase x).erase v).erase u = R := by
    ext z
    simp only [R, mem_erase, mem_univ, and_true]
    tauto
  have hsum_x := sum_superpositionMult_erase_eq hkle hdlt hA hB x
  have hx1 :=
    Finset.sum_erase_add (univ.erase x) (fun w ↦ superpositionMult A B x w) hv_ex
  have hx2 :=
    Finset.sum_erase_add ((univ.erase x).erase v) (fun w ↦ superpositionMult A B x w) hu_exv
  rw [hR_eq] at hx2
  have hxv0 : superpositionMult A B x v = 0 := by
    rw [superpositionMult_comm]
    exact (superpositionMult_eq_zero_iff A B v x).mpr ⟨hnAvx, hnBvx⟩
  have hxu_comm : superpositionMult A B x u = superpositionMult A B u x :=
    superpositionMult_comm A B x u
  have hx_eq :
      (∑ y ∈ R, superpositionMult A B x y) + superpositionMult A B u x = n - 1 - κ x := by
    omega
  have hku := hkbounds u
  have hkx := hkbounds x
  have hsum_lt :
      ∑ y ∈ R, superpositionMult A B u y < ∑ y ∈ R, superpositionMult A B x y := by
    omega
  obtain ⟨y, hyR, hlt⟩ := Finset.exists_lt_of_sum_lt hsum_lt
  have hyx : y ≠ x := (mem_erase.mp hyR).1
  have hyv : y ≠ v := (mem_erase.mp (mem_erase.mp hyR).2).1
  have hyu : y ≠ u := (mem_erase.mp (mem_erase.mp (mem_erase.mp hyR).2).2).1
  have hle2 : superpositionMult A B x y ≤ 2 := superpositionMult_le_two A B x y
  refine ⟨y, hyu, hyv, hyx, hlt, ?_⟩
  omega

/-- Single-graph multiedge-reduction step: if `G` and `H` share edge `{u, v}`, `G` contains
`{y, x}`, neither `G` nor `H` contains `{v, x}`, `G` does not contain `{u, y}`, and
`H.Adj u y → H.Adj y x`, then switching `{u, v}` and `{y, x}` to `{u, y}` and `{v, x}` in `G`
preserves all vertex degrees of `G` and strictly decreases `#(G ⊓ H).edgeFinset`. -/
private lemma card_inf_edgeSwitch_lt {n : ℕ}
    (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    {u v x y : Fin n}
    (huy : u ≠ y) (hux : u ≠ x) (hvy : v ≠ y) (hvx : v ≠ x)
    (hGuv : G.Adj u v) (hHuv : H.Adj u v) (hGyx : G.Adj y x)
    (hnGuy : ¬ G.Adj u y) (hnGvx : ¬ G.Adj v x) (hnHvx : ¬ H.Adj v x)
    (hH_imp : H.Adj u y → H.Adj y x) :
    #(G.edgeSwitch u v y x ⊓ H).edgeFinset < #(G ⊓ H).edgeFinset := by
  let E : Finset (Sym2 (Fin n)) := (G ⊓ H).edgeFinset
  let E' : Finset (Sym2 (Fin n)) := (G.edgeSwitch u v y x ⊓ H).edgeFinset
  have huv_mem : s(u, v) ∈ E := mem_edgeFinset.mpr ⟨hGuv, hHuv⟩
  have hcard_erase : #(E.erase s(u, v)) + 1 = #E := Finset.card_erase_add_one huv_mem
  change #E' < #E
  by_cases hHuy : H.Adj u y
  · have hHyx : H.Adj y x := hH_imp hHuy
    have hyx_ne_uv : s(y, x) ≠ s(u, v) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact huy rfl
      · exact hvy rfl
    have hyx_mem : s(y, x) ∈ E.erase s(u, v) :=
      mem_erase.mpr ⟨hyx_ne_uv, mem_edgeFinset.mpr ⟨hGyx, hHyx⟩⟩
    have hcard_erase2 : #((E.erase s(u, v)).erase s(y, x)) + 1 = #(E.erase s(u, v)) :=
      Finset.card_erase_add_one hyx_mem
    have hsub : E' ⊆ insert s(u, y) ((E.erase s(u, v)).erase s(y, x)) := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        simp only [E', E, mem_edgeFinset, mem_edgeSet, inf_adj, G.edgeSwitch_adj huy hvx,
          mem_insert, mem_erase] at he ⊢
        rcases he with ⟨⟨hGab, hne1, hne2⟩ | heq1 | heq2, hHab⟩
        · exact Or.inr ⟨hne2, hne1, hGab, hHab⟩
        · exact Or.inl heq1
        · exfalso
          have hvx_edge : s(v, x) ∈ H.edgeSet := heq2 ▸ hHab
          exact hnHvx hvx_edge
    have hle1 : #E' ≤ #(insert s(u, y) ((E.erase s(u, v)).erase s(y, x))) :=
      Finset.card_le_card hsub
    have hle2 :
        #(insert s(u, y) ((E.erase s(u, v)).erase s(y, x))) ≤
          #((E.erase s(u, v)).erase s(y, x)) + 1 :=
      Finset.card_insert_le _ _
    omega
  · have hsub : E' ⊆ E.erase s(u, v) := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        simp only [E', E, mem_edgeFinset, mem_edgeSet, inf_adj, G.edgeSwitch_adj huy hvx,
          mem_erase] at he ⊢
        rcases he with ⟨⟨hGab, hne1, -⟩ | heq1 | heq2, hHab⟩
        · exact ⟨hne1, hGab, hHab⟩
        · exfalso
          have huy_edge : s(u, y) ∈ H.edgeSet := heq1 ▸ hHab
          exact hHuy huy_edge
        · exfalso
          have hvx_edge : s(v, x) ∈ H.edgeSet := heq2 ▸ hHab
          exact hnHvx hvx_edge
    have hle : #E' ≤ #(E.erase s(u, v)) := Finset.card_le_card hsub
    omega

/-- **Section 4 Remark, Step 3 (lines 457–460)**: Whenever `superpositionMult A B u y <
superpositionMult A B x y` at four distinct vertices `u, v, x, y` with `{u, v}` a multiedge and
`{v, x}` a non-edge in `A ⊔ B`, performing the two-edge switch `edgeSwitch u v y x` in either `A`
or `B` preserves the degree sequence realization and strictly reduces the number of overlapping
edges `#(A ⊓ B).edgeFinset`. -/
theorem exists_edgeSwitch_card_inf_lt_of_superpositionMult_lt {n : ℕ}
    {A B : SimpleGraph (Fin n)} [DecidableRel A.Adj] [DecidableRel B.Adj]
    {α β : Fin n → ℕ} (hA : IsRealization A α) (hB : IsRealization B β)
    {u v x y : Fin n} (hAuv : A.Adj u v) (hBuv : B.Adj u v)
    (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v)
    (hnAvx : ¬ A.Adj v x) (hnBvx : ¬ B.Adj v x)
    (hlt : superpositionMult A B u y < superpositionMult A B x y) :
    (IsRealization (A.edgeSwitch u v y x) α ∧
        #(A.edgeSwitch u v y x ⊓ B).edgeFinset < #(A ⊓ B).edgeFinset) ∨
      (IsRealization (B.edgeSwitch u v y x) β ∧
        #(A ⊓ B.edgeSwitch u v y x).edgeFinset < #(A ⊓ B).edgeFinset) := by
  have hchoice :
      (A.Adj y x ∧ ¬ A.Adj u y ∧ (B.Adj u y → B.Adj y x)) ∨
        (B.Adj y x ∧ ¬ B.Adj u y ∧ (A.Adj u y → A.Adj y x)) := by
    by_cases hA_case : A.Adj x y ∧ ¬ A.Adj u y
    · refine Or.inl ⟨hA_case.1.symm, hA_case.2, fun hBuy ↦ ?_⟩
      by_contra hnByx
      have hnBxy : ¬ B.Adj x y := fun h ↦ hnByx h.symm
      simp [superpositionMult, hA_case.1, hA_case.2, hBuy, hnBxy] at hlt
    · have hAle : (if A.Adj x y then 1 else 0) ≤ (if A.Adj u y then 1 else 0) := by
        by_cases h1 : A.Adj x y <;> by_cases h2 : A.Adj u y <;> simp_all
      have hBlt : (if B.Adj u y then 1 else 0) < (if B.Adj x y then 1 else 0) := by
        dsimp [superpositionMult] at hlt
        omega
      have hBxy : B.Adj x y := by
        by_contra hnBxy
        simp [hnBxy] at hBlt
      have hnBuy : ¬ B.Adj u y := by
        intro hBuy
        simp [hBuy, hBxy] at hBlt
      refine Or.inr ⟨hBxy.symm, hnBuy, fun hAuy ↦ ?_⟩
      by_contra hnAyx
      have hnAxy : ¬ A.Adj x y := fun h ↦ hnAyx h.symm
      simp [superpositionMult, hnAxy, hAuy, hBxy, hnBuy] at hlt
  rcases hchoice with ⟨hAyx, hnAuy, hB_imp⟩ | ⟨hByx, hnBuy, hA_imp⟩
  · left
    refine ⟨fun i ↦ ?_,
      card_inf_edgeSwitch_lt A B hyu.symm hxu.symm hyv.symm hxv.symm
        hAuv hBuv hAyx hnAuy hnAvx hnBvx hB_imp⟩
    rw [A.ncard_neighborSet_edgeSwitch hyu.symm hxu.symm hyv.symm hxv.symm
      hAuv hAyx hnAuy hnAvx i]
    exact hA i
  · right
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [B.ncard_neighborSet_edgeSwitch hyu.symm hxu.symm hyv.symm hxv.symm
        hBuv hByx hnBuy hnBvx i]
      exact hB i
    · have hltB :=
        card_inf_edgeSwitch_lt B A hyu.symm hxu.symm hyv.symm hxv.symm
          hBuv hAuv hByx hnBuy hnBvx hnAvx hA_imp
      have hcomm1 : (B.edgeSwitch u v y x ⊓ A).edgeFinset =
          (A ⊓ B.edgeSwitch u v y x).edgeFinset := by
        ext e
        simp [inf_comm]
      have hcomm2 : (B ⊓ A).edgeFinset = (A ⊓ B).edgeFinset := by
        ext e
        simp [inf_comm]
      rwa [hcomm1, hcomm2] at hltB

/-- **Combined Section 4 Edge-Switching Lemma (lines 447–468 — Chen 1988 / Seacrest 2011)**:
If `A` realizes `d - κ`, `B` realizes `complementSeq d`, and `A` and `B` share at least one edge
`{u, v}`, then there exist vertices `x, y` such that switching `(u, v, y, x)` in either `A` or `B`
yields a realization with strictly fewer overlapping edges. -/
theorem exists_edgeSwitch_card_inf_lt {n k : ℕ}
    {A B : SimpleGraph (Fin n)} [DecidableRel A.Adj] [DecidableRel B.Adj]
    {d κ : Fin n → ℕ} (hkle : ∀ i, κ i ≤ d i) (hdlt : ∀ i, d i < n)
    (hkbounds : ∀ i, k ≤ κ i ∧ κ i ≤ k + 1)
    (hA : IsRealization A (fun i ↦ d i - κ i))
    (hB : IsRealization B (complementSeq d))
    {u v : Fin n} (hAuv : A.Adj u v) (hBuv : B.Adj u v) :
    ∃ x y : Fin n,
      ((IsRealization (A.edgeSwitch u v y x) (fun i ↦ d i - κ i) ∧
          #(A.edgeSwitch u v y x ⊓ B).edgeFinset < #(A ⊓ B).edgeFinset) ∨
        (IsRealization (B.edgeSwitch u v y x) (complementSeq d) ∧
          #(A ⊓ B.edgeSwitch u v y x).edgeFinset < #(A ⊓ B).edgeFinset)) := by
  obtain ⟨x, hxu, hxv, hnAvx, hnBvx, -⟩ :=
    exists_superpositionMult_eq_zero hkle hdlt hA hB hAuv hBuv
  obtain ⟨y, hyu, hyv, _, hlt, -⟩ :=
    exists_superpositionMult_lt hkle hdlt hkbounds hA hB hAuv hBuv hxu hxv hnAvx hnBvx
  exact ⟨x, y,
    exists_edgeSwitch_card_inf_lt_of_superpositionMult_lt
      hA hB hAuv hBuv hxu hxv hyu hyv hnAvx hnBvx hlt⟩

/-! ### 2. Theorem 2 (Kundu 1973) and Conjecture 1 (Rao–Rao $k$-Factor Criterion) -/

private lemma exists_adj_of_not_disjoint {n : ℕ} {A B : SimpleGraph (Fin n)}
    (h : ¬ Disjoint A B) : ∃ u v : Fin n, A.Adj u v ∧ B.Adj u v := by
  by_contra! hno
  apply h
  rw [disjoint_iff_inf_le]
  intro u v huv
  exact hno u v huv.1 huv.2

private lemma arePackable_of_card_inf_le {n k : ℕ} {d κ : Fin n → ℕ}
    (hkle : ∀ i, κ i ≤ d i) (hdlt : ∀ i, d i < n)
    (hkbounds : ∀ i, k ≤ κ i ∧ κ i ≤ k + 1) :
    ∀ (m : ℕ) (A B : SimpleGraph (Fin n)) [DecidableRel A.Adj] [DecidableRel B.Adj],
      IsRealization A (fun i ↦ d i - κ i) →
      IsRealization B (complementSeq d) →
      #(A ⊓ B).edgeFinset ≤ m →
      ArePackable (fun i ↦ d i - κ i) (complementSeq d) := by
  intro m
  induction m with
  | zero =>
    intro A B _ _ hA hB hm
    by_cases hdisj : Disjoint A B
    · exact ⟨A, B, hA, hB, hdisj⟩
    · obtain ⟨u, v, hAuv, hBuv⟩ := exists_adj_of_not_disjoint hdisj
      have hmem : s(u, v) ∈ (A ⊓ B).edgeFinset := mem_edgeFinset.mpr ⟨hAuv, hBuv⟩
      have hpos : 0 < #(A ⊓ B).edgeFinset := Finset.card_pos.mpr ⟨s(u, v), hmem⟩
      omega
  | succ m ih =>
    intro A B _ _ hA hB hm
    by_cases hdisj : Disjoint A B
    · exact ⟨A, B, hA, hB, hdisj⟩
    · obtain ⟨u, v, hAuv, hBuv⟩ := exists_adj_of_not_disjoint hdisj
      obtain ⟨x, y, ⟨hA', hltA⟩ | ⟨hB', hltB⟩⟩ :=
        exists_edgeSwitch_card_inf_lt hkle hdlt hkbounds hA hB hAuv hBuv
      · exact ih (A.edgeSwitch u v y x) B hA' hB (by omega)
      · exact ih A (B.edgeSwitch u v y x) hA hB' (by omega)

/-- **Chen's Packing Theorem (`arXiv:2410.18999v1`, Section 4, lines 413–491)**: Under the
hypotheses of Kundu's Theorem 2, the sequences `d - κ` and `complementSeq d` pack
(`ArePackable`). -/
theorem arePackable_sub_complementSeq {n k : ℕ} {d κ : Fin n → ℕ}
    (hd : SimpleGraph.IsGraphical d)
    (hsub : SimpleGraph.IsGraphical (fun i ↦ d i - κ i))
    (hkle : ∀ i, κ i ≤ d i)
    (hkbounds : ∀ i, k ≤ κ i ∧ κ i ≤ k + 1) :
    ArePackable (fun i ↦ d i - κ i) (complementSeq d) := by
  classical
  rcases hd with ⟨G, hG⟩
  rcases hsub with ⟨A₀, hA₀⟩
  have hdlt : ∀ i, d i < n := IsRealization.lt_of_mem hG
  have hB₀ : IsRealization Gᶜ (complementSeq d) := IsRealization.compl hG
  exact arePackable_of_card_inf_le hkle hdlt hkbounds #(A₀ ⊓ Gᶜ).edgeFinset A₀ Gᶜ hA₀ hB₀ le_rfl

/-- **Theorem 2 (`arXiv:2410.18999v1`, Section 1, lines 79–83 — Kundu 1973)**:
Let `d` and `d - κ` be graphical sequences on `Fin n` such that `κ i ≤ d i` and
`k ≤ κ i ≤ k + 1` for all `i`. Then there exists a graph realizing `d` that contains a
`(κ₁, ..., κₙ)`-factor (`HasSeqFactorRealization d κ`). -/
theorem kundu_seqFactor_theorem {n k : ℕ} {d κ : Fin n → ℕ}
    (hd : SimpleGraph.IsGraphical d)
    (hsub : SimpleGraph.IsGraphical (fun i ↦ d i - κ i))
    (hkle : ∀ i, κ i ≤ d i)
    (hkbounds : ∀ i, k ≤ κ i ∧ κ i ≤ k + 1) :
    HasSeqFactorRealization d κ := by
  obtain ⟨A, B, hA, hB, hdisj⟩ := arePackable_sub_complementSeq hd hsub hkle hkbounds
  rcases hd with ⟨G, hG⟩
  obtain ⟨hBc, hfac⟩ :=
    isRealization_compl_and_isSeqFactor_of_disjoint hkle (IsRealization.lt_of_mem hG) hA hB hdisj
  exact ⟨Bᶜ, Bᶜ \ A, hBc, hfac⟩

/-- **Conjecture 1 (`arXiv:2410.18999v1`, Section 1, lines 72–75 — Rao–Rao / Kundu $k$-factor
theorem)**: A graphical degree sequence `d : Fin n → ℕ` is $k$-factorable if and only if
`k ≤ d i` for all `i` and `(d₁ - k, ..., dₙ - k)` is graphical. -/
theorem isKFactorableSequence_iff_isGraphical_sub {n k : ℕ} {d : Fin n → ℕ}
    (hd : SimpleGraph.IsGraphical d) :
    IsKFactorableSequence d k ↔
      (∀ i, k ≤ d i) ∧ SimpleGraph.IsGraphical (fun i ↦ d i - k) := by
  constructor
  · exact IsKFactorableSequence.le_and_isGraphical_sub
  · rintro ⟨hkle, hsub⟩
    rw [← hasSeqFactorRealization_const_iff]
    exact kundu_seqFactor_theorem hd hsub hkle (fun _ ↦ ⟨le_rfl, Nat.le_succ k⟩)

/-! ### 3. Section 4 Worked Example (Figures 10–14) and Section 5 Complexity Bound -/

/-- The Section 4 worked-example degree sequence $\pi = (3, 3, 3, 3, 2, 2)$ (`arXiv:2410.18999v1`,
line 416). -/
def sec4Seq : Fin 6 → ℕ := ![3, 3, 3, 3, 2, 2]

/-- The edge set of the initial realization $A$ of $\pi - 1 = (2, 2, 2, 2, 1, 1)$ (Figure 10a):
the $4$-cycle $0\text{--}1\text{--}2\text{--}3\text{--}0$ and the edge $4\text{--}5$. -/
def sec4EdgesA₀ : Finset (Sym2 (Fin 6)) :=
  {s(0, 1), s(1, 2), s(2, 3), s(3, 0), s(4, 5)}

/-- The initial realization $A$ of $\pi - 1 = (2, 2, 2, 2, 1, 1)$ (Figure 10a). -/
def sec4GraphA₀ : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet (sec4EdgesA₀ : Set (Sym2 (Fin 6)))

instance instDecidableRelSec4GraphA₀Adj : DecidableRel sec4GraphA₀.Adj :=
  fun u v ↦ decidable_of_iff (s(u, v) ∈ sec4EdgesA₀ ∧ u ≠ v) (by simp [sec4GraphA₀])

/-- The edge set of the initial realization $B$ of $6 - 1 - \pi = (2, 2, 2, 2, 3, 3)$
(Figure 10b): the $6$-cycle $0\text{--}1\text{--}4\text{--}2\text{--}3\text{--}5\text{--}0$ with
chord $4\text{--}5$. -/
def sec4EdgesB₀ : Finset (Sym2 (Fin 6)) :=
  {s(0, 1), s(1, 4), s(4, 2), s(2, 3), s(3, 5), s(5, 0), s(4, 5)}

/-- The initial realization $B$ of $6 - 1 - \pi = (2, 2, 2, 2, 3, 3)$ (Figure 10b). -/
def sec4GraphB₀ : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet (sec4EdgesB₀ : Set (Sym2 (Fin 6)))

instance instDecidableRelSec4GraphB₀Adj : DecidableRel sec4GraphB₀.Adj :=
  fun u v ↦ decidable_of_iff (s(u, v) ∈ sec4EdgesB₀ ∧ u ≠ v) (by simp [sec4GraphB₀])

/-- The first edge-switched graph $B_1$ (Figure 11b / Figure 13 left, lines 434–435 & 461–467),
obtained from `sec4GraphB₀` by switching `{5, 4}` and `{1, 0}` to `{5, 1}` and `{4, 0}`
(`u = 5, v = 4, y = 1, x = 0`, 1-indexed `{6, 5}` and `{2, 1}` to `{6, 2}` and `{5, 1}`). -/
def sec4GraphB₁ : SimpleGraph (Fin 6) :=
  sec4GraphB₀.edgeSwitch 5 4 1 0

instance instDecidableRelSec4GraphB₁Adj : DecidableRel sec4GraphB₁.Adj :=
  SimpleGraph.instDecidableRelEdgeSwitchAdj sec4GraphB₀ 5 4 1 0

/-- The second edge-switched graph $A_1$ (Figure 12 / Figure 13 right, lines 469–470),
obtained from `sec4GraphA₀` by switching `{0, 1}` and `{2, 3}` to `{0, 2}` and `{1, 3}`
(1-indexed `{1, 2}` and `{3, 4}` to `{1, 3}` and `{2, 4}`). -/
def sec4GraphA₁ : SimpleGraph (Fin 6) :=
  sec4GraphA₀.edgeSwitch 0 1 2 3

instance instDecidableRelSec4GraphA₁Adj : DecidableRel sec4GraphA₁.Adj :=
  SimpleGraph.instDecidableRelEdgeSwitchAdj sec4GraphA₀ 0 1 2 3

/-- The initial graph `sec4GraphA₀` realizes $\pi - 1 = (2, 2, 2, 2, 1, 1)$ (Figure 10a). -/
theorem isRealization_sec4GraphA₀ :
    IsRealization sec4GraphA₀ (fun i ↦ sec4Seq i - 1) := by
  rw [isRealization_iff_degree]
  decide

/-- The initial graph `sec4GraphB₀` realizes $6 - 1 - \pi = (2, 2, 2, 2, 3, 3)$ (Figure 10b). -/
theorem isRealization_sec4GraphB₀ :
    IsRealization sec4GraphB₀ (complementSeq sec4Seq) := by
  rw [isRealization_iff_degree]
  decide

private lemma card_edgeFinset_eq_of_sum_degrees (G : SimpleGraph (Fin 6))
    [DecidableRel G.Adj] [inst : Fintype G.edgeSet] {m : ℕ}
    (h : ∑ v : Fin 6, G.degree v = 2 * m) : #G.edgeFinset = m := by
  have hinst : inst = SimpleGraph.fintypeEdgeSet G := Subsingleton.elim _ _
  subst hinst
  have hsum := G.sum_degrees_eq_twice_card_edges
  omega

/-- Strict multiedge count reduction across the two switches in Section 4 (Figures 10–13):
the number of overlapping edges drops from $3$ to $1$ after the first switch and to $0$ after the
second switch. -/
theorem card_inf_sec4_trace :
    #(sec4GraphA₀ ⊓ sec4GraphB₀).edgeFinset = 3 ∧
      #(sec4GraphA₀ ⊓ sec4GraphB₁).edgeFinset = 1 ∧
      #(sec4GraphA₁ ⊓ sec4GraphB₁).edgeFinset = 0 :=
  ⟨card_edgeFinset_eq_of_sum_degrees _ (by decide),
    card_edgeFinset_eq_of_sum_degrees _ (by decide),
    card_edgeFinset_eq_of_sum_degrees _ (by decide)⟩

/-- After the two switches of Section 4, `sec4GraphA₁` and `sec4GraphB₁` are edge-disjoint
(Figure 13). -/
theorem disjoint_sec4GraphA₁_sec4GraphB₁ : Disjoint sec4GraphA₁ sec4GraphB₁ := by
  rw [disjoint_iff_inf_le]
  change ∀ u v : Fin 6, (sec4GraphA₁ ⊓ sec4GraphB₁).Adj u v → (⊥ : SimpleGraph (Fin 6)).Adj u v
  decide

/-- **Section 4 Worked Example Conclusion (Figure 14, lines 490–499)**:
The complement `sec4GraphB₁ᶜ` realizes $\pi = (3, 3, 3, 3, 2, 2)$ and contains
`sec4GraphB₁ᶜ \ sec4GraphA₁` as a $1$-factor. -/
theorem isRealization_and_isKFactor_sec4 :
    IsRealization sec4GraphB₁ᶜ sec4Seq ∧
      sec4GraphB₁ᶜ.IsKFactor (sec4GraphB₁ᶜ \ sec4GraphA₁) 1 := by
  have hA₁ : IsRealization sec4GraphA₁ (fun i ↦ sec4Seq i - 1) := by
    rw [isRealization_iff_degree]
    decide
  have hB₁ : IsRealization sec4GraphB₁ (complementSeq sec4Seq) := by
    rw [isRealization_iff_degree]
    decide
  have hkle : ∀ i : Fin 6, (fun _ ↦ 1) i ≤ sec4Seq i := by decide
  have hdlt : ∀ i : Fin 6, sec4Seq i < 6 := by decide
  obtain ⟨hBc, hfac⟩ :=
    isRealization_compl_and_isSeqFactor_of_disjoint
      hkle hdlt hA₁ hB₁ disjoint_sec4GraphA₁_sec4GraphB₁
  exact ⟨hBc, (isSeqFactor_const_iff_isKFactor _ _ 1).mp hfac⟩

/-- One degree-preserving edge-switching step of Algorithm 4 (Chen 1988 / Seacrest 2011,
`arXiv:2410.18999v1`, lines 513–517): from a pair `(A, B)`, pick a shared edge `{u, v}` and
vertices `x, y` and replace either `A` or `B` by its two-edge switch `edgeSwitch u v y x`,
preserving realizations and strictly decreasing `#(A ⊓ B).edgeFinset`. -/
def ChenSwitchStep {n : ℕ} (α β : Fin n → ℕ)
    (A B A' B' : SimpleGraph (Fin n)) : Prop :=
  ∃ u v x y : Fin n, A.Adj u v ∧ B.Adj u v ∧
    ((A' = A.edgeSwitch u v y x ∧ B' = B ∧ IsRealization A' α) ∨
      (A' = A ∧ B' = B.edgeSwitch u v y x ∧ IsRealization B' β))

/-- A finite `t`-step execution of Algorithm 4's edge-switching loop from `(A₀, B₀)` to `(A₁, B₁)`
(`arXiv:2410.18999v1`, Section 4 Algorithm 4 & Section 5). -/
inductive ChenSwitchSteps {n : ℕ} (α β : Fin n → ℕ) :
    ℕ → SimpleGraph (Fin n) → SimpleGraph (Fin n) →
      SimpleGraph (Fin n) → SimpleGraph (Fin n) → Prop
  | refl (A B : SimpleGraph (Fin n)) : ChenSwitchSteps α β 0 A B A B
  | step {t : ℕ} {A₀ B₀ A₁ B₁ A₂ B₂ : SimpleGraph (Fin n)}
      (hstep : ChenSwitchStep α β A₀ B₀ A₁ B₁)
      (hrest : ChenSwitchSteps α β t A₁ B₁ A₂ B₂) :
      ChenSwitchSteps α β (t + 1) A₀ B₀ A₂ B₂

private lemma exists_chenSwitchSteps_of_card_inf_le {n k : ℕ} {d κ : Fin n → ℕ}
    (hkle : ∀ i, κ i ≤ d i) (hdlt : ∀ i, d i < n)
    (hkbounds : ∀ i, k ≤ κ i ∧ κ i ≤ k + 1) :
    ∀ (m : ℕ) (A B : SimpleGraph (Fin n)) [DecidableRel A.Adj] [DecidableRel B.Adj],
      IsRealization A (fun i ↦ d i - κ i) →
      IsRealization B (complementSeq d) →
      #(A ⊓ B).edgeFinset ≤ m →
      ∃ (t : ℕ) (A' B' : SimpleGraph (Fin n)),
        t ≤ m ∧
        ChenSwitchSteps (fun i ↦ d i - κ i) (complementSeq d) t A B A' B' ∧
        IsRealization A' (fun i ↦ d i - κ i) ∧
        IsRealization B' (complementSeq d) ∧
        Disjoint A' B' := by
  intro m
  induction m with
  | zero =>
    intro A B _ _ hA hB hm
    by_cases hdisj : Disjoint A B
    · exact ⟨0, A, B, le_rfl, ChenSwitchSteps.refl A B, hA, hB, hdisj⟩
    · obtain ⟨u, v, hAuv, hBuv⟩ := exists_adj_of_not_disjoint hdisj
      have hmem : s(u, v) ∈ (A ⊓ B).edgeFinset := mem_edgeFinset.mpr ⟨hAuv, hBuv⟩
      have hpos : 0 < #(A ⊓ B).edgeFinset := Finset.card_pos.mpr ⟨s(u, v), hmem⟩
      omega
  | succ m ih =>
    intro A B _ _ hA hB hm
    by_cases hdisj : Disjoint A B
    · exact ⟨0, A, B, Nat.zero_le _, ChenSwitchSteps.refl A B, hA, hB, hdisj⟩
    · obtain ⟨u, v, hAuv, hBuv⟩ := exists_adj_of_not_disjoint hdisj
      obtain ⟨x, y, ⟨hA', hltA⟩ | ⟨hB', hltB⟩⟩ :=
        exists_edgeSwitch_card_inf_lt hkle hdlt hkbounds hA hB hAuv hBuv
      · obtain ⟨t, A', B', ht, hsteps, hA'', hB'', hdisj'⟩ :=
          ih (A.edgeSwitch u v y x) B hA' hB (by omega)
        exact ⟨t + 1, A', B', Nat.succ_le_succ ht,
          ChenSwitchSteps.step ⟨u, v, x, y, hAuv, hBuv, Or.inl ⟨rfl, rfl, hA'⟩⟩ hsteps,
          hA'', hB'', hdisj'⟩
      · obtain ⟨t, A', B', ht, hsteps, hA'', hB'', hdisj'⟩ :=
          ih A (B.edgeSwitch u v y x) hA hB' (by omega)
        exact ⟨t + 1, A', B', Nat.succ_le_succ ht,
          ChenSwitchSteps.step ⟨u, v, x, y, hAuv, hBuv, Or.inr ⟨rfl, rfl, hB'⟩⟩ hsteps,
          hA'', hB'', hdisj'⟩

/-- **Section 5 Complexity Model (`arXiv:2410.18999v1`, lines 525–541)**:
The work count $n^2 + mn$ of Chen's algorithm on an $n$-vertex instance with $m$ initial
overlapping edges ($n^2$ adjacency-matrix logical-AND entries plus at most $m$ multiedge-removal
iterations taking $O(n)$ search and $O(1)$ switching work each). -/
def chenAlgorithmWork (n m : ℕ) : ℕ :=
  n ^ 2 + m * n

@[simp]
theorem chenAlgorithmWork_def (n m : ℕ) :
    chenAlgorithmWork n m = n ^ 2 + m * n := rfl

/-- **Algorithm 4 Iteration and Work Bound (`arXiv:2410.18999v1`, Section 5, lines 525–541)**:
Starting from any initial realizations `A₀` of `d - κ` and `B₀` of `complementSeq d` having
`m = #(A₀ ⊓ B₀).edgeFinset` overlapping edges, Algorithm 4 terminates in `t ≤ m` two-edge
switches at edge-disjoint realizations `(A', B')`, yielding a realization `B'ᶜ` of `d` with
`κ`-factor `B'ᶜ \ A'` and total work `n^2 + t * n ≤ chenAlgorithmWork n m`. -/
theorem exists_chenSwitchSteps_disjoint_and_work_le {n k : ℕ} {d κ : Fin n → ℕ}
    (hkle : ∀ i, κ i ≤ d i) (hdlt : ∀ i, d i < n)
    (hkbounds : ∀ i, k ≤ κ i ∧ κ i ≤ k + 1)
    (A₀ B₀ : SimpleGraph (Fin n)) [DecidableRel A₀.Adj] [DecidableRel B₀.Adj]
    (hA₀ : IsRealization A₀ (fun i ↦ d i - κ i))
    (hB₀ : IsRealization B₀ (complementSeq d)) :
    ∃ (t : ℕ) (A' B' : SimpleGraph (Fin n)),
      t ≤ #(A₀ ⊓ B₀).edgeFinset ∧
      n ^ 2 + t * n ≤ chenAlgorithmWork n #(A₀ ⊓ B₀).edgeFinset ∧
      ChenSwitchSteps (fun i ↦ d i - κ i) (complementSeq d) t A₀ B₀ A' B' ∧
      IsRealization B'ᶜ d ∧ IsSeqFactor B'ᶜ (B'ᶜ \ A') κ := by
  obtain ⟨t, A', B', ht, hsteps, hA', hB', hdisj⟩ :=
    exists_chenSwitchSteps_of_card_inf_le hkle hdlt hkbounds #(A₀ ⊓ B₀).edgeFinset A₀ B₀ hA₀ hB₀
      le_rfl
  obtain ⟨hBc, hfac⟩ := isRealization_compl_and_isSeqFactor_of_disjoint hkle hdlt hA' hB' hdisj
  exact ⟨t, A', B', ht, Nat.add_le_add_left (Nat.mul_le_mul_right n ht) (n ^ 2), hsteps, hBc, hfac⟩

/-- When the initial number of overlapping edges satisfies $m \le n$, Chen's algorithm performs at
most $2n^2$ elementary steps. -/
theorem chenAlgorithmWork_le_two_mul_sq {n m : ℕ} (hm : m ≤ n) :
    chenAlgorithmWork n m ≤ 2 * n ^ 2 := by
  rw [chenAlgorithmWork_def, two_mul, sq]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right n hm) (n * n)

/-- Since any $n$-vertex simple graph intersection has at most $n(n - 1)/2 \le n^2$ overlapping
edges, `chenAlgorithmWork n m` is bounded by $n^2 + (n(n - 1)/2)n \le n^2 + n^3$. -/
theorem chenAlgorithmWork_le_of_le_max_edges {n m : ℕ} (hm : m ≤ n * (n - 1) / 2) :
    chenAlgorithmWork n m ≤ n ^ 2 + (n * (n - 1) / 2) * n ∧
      chenAlgorithmWork n m ≤ n ^ 2 + n ^ 3 := by
  refine ⟨Nat.add_le_add_left (Nat.mul_le_mul_right n hm) (n ^ 2), ?_⟩
  have hm_sq : m ≤ n ^ 2 := by
    calc
      m ≤ n * (n - 1) / 2 := hm
      _ ≤ n * (n - 1) := Nat.div_le_self _ 2
      _ ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      _ = n ^ 2 := (sq n).symm
  rw [chenAlgorithmWork_def, pow_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right n hm_sq) (n ^ 2)

end Papers.arxiv_2410_18999
