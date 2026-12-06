module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Joaquín Bernal, Diana H.
   Bueno-Carreño, Juan Jacobo Simón, "Cyclic and BCH Codes whose Minimum Distance Equals their
   Maximum BCH bound", arXiv:2402.03965, https://arxiv.org/abs/2402.03965. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03965.BCHApplications

/-!
# Concrete BCH Code Examples (Examples 25, 27, 29, 30, and 31)

This module formalizes the concrete worked BCH examples from Section 4 of José Joaquín Bernal,
Diana H. Bueno-Carreño, and Juan Jacobo Simón, *"Cyclic and BCH Codes whose Minimum Distance Equals
their Maximum BCH bound"* (`arXiv:2402.03965`):
* `Papers.arxiv_2402_03965.example_twenty_five_n45` (Example 25, $n = 45$):
  $B_2(\beta, 5, 1)$ and $B_2(\beta, 5, 16)$ of dimension $29$ with $d = \Delta = 5$.
* `Papers.arxiv_2402_03965.example_twenty_seven_n15` (Example 27, $n = 15$):
  non-BCH code $C = (\varphi^{-1}_{\alpha, \overline{X g_3}})$ ($\dim C = 8$, $d = \Delta = 4$,
  $\mathrm{Bose}(C) = 0$) and its extension $B_2(\alpha, 4, 13)$ ($\dim = 10$, $d = \Delta = 4$).
* `Papers.arxiv_2402_03965.example_twenty_nine_n15` (Example 29, $n = 15$):
  all dimensional-extended BCH codes from Example 22, plus the note on $B_2(\alpha, 5, 11)$ having
  dimension $7$ (from $h_2 h_3 h_5$) rather than $10$ (`main.tex:650`).
* `Papers.arxiv_2402_03965.example_thirty_n21` (Example 30, $n = 21$):
  all dimensional-extended BCH codes from Example 23, plus the note that
  $(\varphi^{-1}_{\alpha, h_1 h_3 h_5 h_6})$ equals $B_2(\alpha, 4, 13)$ of dimension $10$
  ($d = \Delta = 5$), $B_2(\alpha, 10, 17)$ has dimension $2$, and Theorem 24 yields
  $B_2(\alpha, 5, 17)$ of dimension $12$ with $d = \Delta = 5$ (`main.tex:656`).
* `Papers.arxiv_2402_03965.example_thirty_one_n33` (Example 31, $n = 33$):
  $B_2(\alpha, 3, 31)$ of dimension $23$ with $d = \Delta = 3$ from
  $g = \min(\alpha) \min(\alpha^3) \min(\alpha^5)$.
-/

public section

open TauCeti Finset Polynomial

namespace Papers.arxiv_2402_03965

section ConcreteBCHExamples

/-- **Example 25**: for $q = 2, n = 45$, $\beta \in U_{45}$
with $\beta^{12} + \beta^3 + 1 = 0$, $C_{19}$ and $C'_{19}$ from Example 19:
* Theorem 24 produces $C_1 = B_2(\beta, 5, 1)$ with $C_{19} \le C_1$, $\dim C_1 = 29$, and
  $d(C_1) = \Delta(C_1) = 5$;
* replacing $T$ by $T' = C_2(1) \cup C_2(9) = \mathrm{bchDefiningSet}\,2\,5\,16$ produces
  $C_2 = B_2(\beta, 5, 16)$ with $C'_{19} \le C_2$, $\dim C_2 = 29$, and $d(C_2) = \Delta(C_2) = 5$.
-/
theorem example_twenty_five_n45 {L : Type*} [Field L] [Algebra (ZMod 2) L] {β : L}
    (hβ : IsPrimitiveRoot β 45) (hβ_min : β ^ 12 + β ^ 3 + 1 = 0) :
    let Sg : Finset ℕ :=
      {40, 39, 38, 36, 35, 32, 30, 25, 24, 23, 21, 20, 17, 15, 10, 9, 8, 6, 5, 2, 0}
    let g := binPoly Sg
    let f := polyModXn 45 (X ^ 5 * g.map (algebraMap (ZMod 2) L))
    let C₁₉ := fourierCyclicCode (ZMod 2) 45 β f
    let D' : Finset (ZMod 45) :=
      cyclotomicCoset 2 1 ∪ cyclotomicCoset 2 3 ∪ cyclotomicCoset 2 9
    let C'₁₉ := fourierCyclicCode (ZMod 2) 45 β (indicatorPoly (R := L) 45 D'ᶜ)
    let T := bchDefiningSet 2 5 (1 : ZMod 45)
    let T' := bchDefiningSet 2 5 (16 : ZMod 45)
    let C₁ := bchCode (ZMod 2) 45 β 5 1
    let C₂ := bchCode (ZMod 2) 45 β 5 16
    T = cyclotomicCoset 2 1 ∪ cyclotomicCoset 2 3 ∧
    45 - T.card = 29 ∧
    definingSetBCHBound T = 5 ∧
    definingSetBCHBound (T.image ((7 : ZMod 45) * ·)) = 5 ∧
    C₁₉ ≤ C₁ ∧
    Module.finrank (ZMod 2) C₁ = 29 ∧
    (C₁ : Set (Fin 45 → ZMod 2)).hammingMinDist = maxBCHBound L C₁ ∧
    maxBCHBound L C₁ = 5 ∧
    T' = cyclotomicCoset 2 1 ∪ cyclotomicCoset 2 9 ∧
    45 - T'.card = 29 ∧
    definingSetBCHBound T' = 5 ∧
    definingSetBCHBound (T'.image ((7 : ZMod 45) * ·)) = 5 ∧
    C'₁₉ ≤ C₂ ∧
    Module.finrank (ZMod 2) C₂ = 29 ∧
    (C₂ : Set (Fin 45 → ZMod 2)).hammingMinDist = maxBCHBound L C₂ ∧
    maxBCHBound L C₂ = 5 := by
  dsimp only
  have hn : ((45 : ℕ) : ZMod 2) ≠ 0 := by decide
  have hc12 : ∀ a : ZMod 45,
      cyclotomicCoset 2 a = (Finset.range 12).image fun k ↦ (2 : ZMod 45) ^ k * a :=
    cyclotomicCoset_eq_image_range (by decide) (by decide)
  have hex19 := example_nineteen_n45 hβ hβ_min
  dsimp only at hex19
  rcases hex19 with ⟨_, _, hg_dvd, hg_deg, _, _, _, _, hf_mem, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, hC'_def, hC'_dim, hC'_eq, hC'_max⟩
  let Sg : Finset ℕ :=
    {40, 39, 38, 36, 35, 32, 30, 25, 24, 23, 21, 20, 17, 15, 10, 9, 8, 6, 5, 2, 0}
  let g := binPoly Sg
  have hthm := bchCode_hammingMinDist_eq_maxBCHBound_of_idftPoly_mem_range hn hβ hβ
    (natDegree_binPoly_lt (by decide) (by decide)) hg_dvd 5 hf_mem
  dsimp only at hthm
  have hδ_eq : 45 - g.natDegree = 5 := by rw [hg_deg]
  have hb_eq : ((g.natDegree + 5 + 1 : ℕ) : ZMod 45) = (1 : ZMod 45) := by
    rw [hg_deg]; decide
  rw [hδ_eq, hb_eq] at hthm
  have hT_card : 45 - (bchDefiningSet (Fintype.card (ZMod 2)) 5 (1 : ZMod 45)).card = 29 := by
    rw [ZMod.card 2, bchDefiningSet_def]; simp_rw [hc12]; decide
  have hT'_card : 45 - (bchDefiningSet (Fintype.card (ZMod 2)) 5 (16 : ZMod 45)).card = 29 := by
    rw [ZMod.card 2, bchDefiningSet_def]; simp_rw [hc12]; decide
  have hC₁_dim : Module.finrank (ZMod 2) (bchCode (ZMod 2) 45 β 5 1) = 29 := by
    rw [finrank_bchCode hn hβ, hT_card]
  have hC₂_dim : Module.finrank (ZMod 2) (bchCode (ZMod 2) 45 β 5 16) = 29 := by
    rw [finrank_bchCode hn hβ, hT'_card]
  let D' : Finset (ZMod 45) := cyclotomicCoset 2 1 ∪ cyclotomicCoset 2 3 ∪ cyclotomicCoset 2 9
  have hC'₁₉_le : fourierCyclicCode (ZMod 2) 45 β (indicatorPoly (R := L) 45 D'ᶜ) ≤
      bchCode (ZMod 2) 45 β 5 16 := by
    refine fourierCyclicCode_le_bchCode hn hβ (natDegree_indicatorPoly_lt _) ?_ ?_
    · refine idftPoly_mem_range_of_hadamardMul_self_of_isUnionOfCyclotomicCosets hn hβ
        (natDegree_indicatorPoly_lt _) (hadamardMul_indicatorPoly_self _) ?_
      rw [polySupportZMod_indicatorPoly,
        isUnionOfCyclotomicCosets_compl_iff (coprime_card_of_natCast_ne_zero hn), ZMod.card 2,
        isUnionOfCyclotomicCosets_iff_forall_mul_mem]
      dsimp [D']
      simp_rw [hc12]
      decide
    · rw [polySupportZMod_indicatorPoly, compl_compl, ZMod.card 2, bchDefiningSet_def]
      dsimp [D']; simp_rw [hc12]; decide
  have hC'₁₉_bot : fourierCyclicCode (ZMod 2) 45 β (indicatorPoly (R := L) 45 D'ᶜ) ≠ ⊥ := by
    intro h0
    have := congrArg (fun C : LinearCode (ZMod 2) (Fin 45) ↦ Module.finrank (ZMod 2) C) h0
    rw [hC'_dim, finrank_bot] at this
    omega
  have hne_T' : bchDefiningSet (Fintype.card (ZMod 2)) 5 (16 : ZMod 45) ≠ Finset.univ := by
    rw [ZMod.card 2, bchDefiningSet_def]; simp_rw [hc12]; decide
  have hC₂ := bchCode_hammingMinDist_eq_maxBCHBound_of_subcode hn hβ hC'₁₉_bot hC'₁₉_le
    (hC'_eq.trans hC'_max) (by decide) hne_T'
  dsimp only at hC₂
  refine ⟨?_, ?_, ?_, ?_, hthm.2.2.2.1, hC₁_dim, hthm.2.1, hthm.2.2.1,
    ?_, ?_, ?_, ?_, hC'₁₉_le, hC₂_dim, hC₂.1, hC₂.2⟩
  · simp only [bchDefiningSet_def]; simp_rw [hc12]; decide
  · simp only [bchDefiningSet_def]; simp_rw [hc12]; decide
  · simp only [bchDefiningSet_def]; simp_rw [hc12]
    exact definingSetBCHBound_eq_of_run (by decide) 0 1 (by decide)
  · simp only [bchDefiningSet_def]; simp_rw [hc12]
    exact definingSetBCHBound_eq_of_run (by decide) 0 41 (by decide)
  · simp only [bchDefiningSet_def]; simp_rw [hc12]; decide
  · simp only [bchDefiningSet_def]; simp_rw [hc12]; decide
  · simp only [bchDefiningSet_def]; simp_rw [hc12]
    exact definingSetBCHBound_eq_of_run (by decide) 0 16 (by decide)
  · simp only [bchDefiningSet_def]; simp_rw [hc12]
    exact definingSetBCHBound_eq_of_run (by decide) 0 26 (by decide)

/-- **Example 27** (lines 624–632): for $q = 2, n = 15$, any primitive $15$-th root of unity
`α : L`, and $g = g_3 = X^{11} + X^8 + X^7 + X^5 + X^3 + X^2 + X + 1$:
* `g ∣ X ^ 15 - 1`, `g.natDegree = 11`, $d^*(g) = 4$, `g`'s support is not a union of
  $2$-cyclotomic cosets ($C_2(7) \not\subseteq \mathrm{supp}(g)$), and
  $\varphi^{-1}_{\alpha, g} \notin \mathbb{F}_2[X]$;
* `f = polyModXn 15 (X * g)` gives the cyclic code $C = (\varphi^{-1}_{\alpha, f})$ with
  $\dim C = 8$, $d(C) = \Delta(C) = 4$, and `codeBoseDistance L C = 0` ($C$ is not a BCH code);
* extending `f` via Theorem 24 gives $C' = B_2(\alpha, 4, 13)$ with $C \le C'$, $\dim C' = 10$,
  and $d(C') = \Delta(C') = 4$. -/
theorem example_twenty_seven_n15 {L : Type*} [Field L] [Algebra (ZMod 2) L] {α : L}
    (hα : IsPrimitiveRoot α 15) :
    let g := binPoly {11, 8, 7, 5, 3, 2, 1, 0}
    let f := polyModXn 15 (X * g.map (algebraMap (ZMod 2) L))
    let C := fourierCyclicCode (ZMod 2) 15 α f
    let C' := bchCode (ZMod 2) 15 α 4 13
    let SgZ : Finset (ZMod 15) := {0, 1, 2, 3, 5, 7, 8, 11}
    let Sxg : Finset (ZMod 15) := {1, 2, 3, 4, 6, 8, 9, 12}
    let Sε : Finset (ZMod 15) := {1, 2, 3, 4, 5, 6, 8, 9, 10, 12}
    g ∣ X ^ 15 - 1 ∧
    g.natDegree = 11 ∧
    polyApparentDist 15 g = 4 ∧
    supportApparentDist SgZ = 4 ∧
    ¬ (cyclotomicCoset 2 (7 : ZMod 15) ⊆ SgZ) ∧
    idftPoly 15 α (g.map (algebraMap (ZMod 2) L)) ∉
      Set.range (Polynomial.map (algebraMap (ZMod 2) L)) ∧
    SgZ.image (· + (1 : ZMod 15)) = Sxg ∧
    IsUnionOfCyclotomicCosets 2 Sxg ∧
    Sxg.card = 8 ∧
    supportApparentDist Sxg = 4 ∧
    idftPoly 15 α f ∈ Set.range (Polynomial.map (algebraMap (ZMod 2) L)) ∧
    Module.finrank (ZMod 2) C = 8 ∧
    (C : Set (Fin 15 → ZMod 2)).hammingMinDist = maxBCHBound L C ∧
    maxBCHBound L C = 4 ∧
    boseDistance 2 Sxgᶜ = 0 ∧
    codeBoseDistance L C = 0 ∧
    Sεᶜ = bchDefiningSet 2 4 (13 : ZMod 15) ∧
    Sε.card = 10 ∧
    supportApparentDist Sε = 4 ∧
    C ≤ C' ∧
    Module.finrank (ZMod 2) C' = 10 ∧
    (C' : Set (Fin 15 → ZMod 2)).hammingMinDist = maxBCHBound L C' ∧
    maxBCHBound L C' = 4 := by
  dsimp only
  have hn : ((15 : ℕ) : ZMod 2) ≠ 0 := by decide
  have hnL : ((15 : ℕ) : L) ≠ 0 := by
    rw [← map_natCast (algebraMap (ZMod 2) L) 15]
    exact (map_ne_zero (algebraMap (ZMod 2) L)).mpr hn
  let Sg : Finset ℕ := {11, 8, 7, 5, 3, 2, 1, 0}
  let g := binPoly Sg
  have hg_dvd : g ∣ X ^ 15 - 1 := by
    refine ⟨binPoly {4, 1, 0}, ?_⟩
    dsimp only [g]
    rw [X_pow_sub_one_eq_binPoly (by decide), eq_comm, binPoly_mul_eq_binPoly_iff]; decide
  have hg_deg : g.natDegree = 11 := by
    rw [natDegree_binPoly_eq_sup (by decide)]; decide
  have happ_g : polyApparentDist 15 g = 4 := by
    rw [polyApparentDist_eq_sub_natDegree_of_dvd_X_pow_sub_one
      (natDegree_binPoly_lt (by decide) (by decide)) hg_dvd, hg_deg]
  have hnot_mem : idftPoly 15 α (g.map (algebraMap (ZMod 2) L)) ∉
      Set.range (Polynomial.map (algebraMap (ZMod 2) L)) := by
    intro hmem
    have hcos := isUnionOfCyclotomicCosets_polySupportZMod_of_idftPoly_mem_range hn hα
      (by rw [Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod 2) L).injective]
          exact natDegree_binPoly_lt (by decide) (by decide)) hmem
    have hsupp : polySupportZMod 15 (g.map (algebraMap (ZMod 2) L)) =
        ({0, 1, 2, 3, 5, 7, 8, 11} : Finset (ZMod 15)) := by
      have h1 : polySupportZMod 15 (g.map (algebraMap (ZMod 2) L)) = polySupportZMod 15 g := by
        ext z
        simp [mem_polySupportZMod, Polynomial.coeff_map]
      rw [h1, polySupportZMod_binPoly (by decide)]
      decide
    rw [hsupp, ZMod.card 2, isUnionOfCyclotomicCosets_def] at hcos
    exact absurd hcos (by decide)
  have hf_mem : idftPoly 15 α (polyModXn 15 (X ^ 1 * g.map (algebraMap (ZMod 2) L))) ∈
      Set.range (Polynomial.map (algebraMap (ZMod 2) L)) :=
    idftPoly_polyModXn_X_pow_mul_binPoly_mem_range hn hα (by decide) 1 (by
      rw [isUnionOfCyclotomicCosets_def]; decide)
  have hC := fourierCyclicCode_hammingMinDist_eq_maxBCHBound hnL hα hα
    (natDegree_binPoly_lt (by decide) (by decide)) hg_dvd 1 hf_mem
  have hC_dim : Module.finrank (ZMod 2)
      (fourierCyclicCode (ZMod 2) 15 α (polyModXn 15 (X * g.map (algebraMap (ZMod 2) L)))) = 8 := by
    have hdim := fourierCyclicCode_finrank_eq_polyWeight hnL hα hα
      (natDegree_binPoly_lt (by decide) (by decide)) 1 hf_mem
    rw [pow_one, polyWeight_binPoly] at hdim
    exact hdim.trans (by decide)
  have hbose_compl : boseDistance 2 ({1, 2, 3, 4, 6, 8, 9, 12} : Finset (ZMod 15))ᶜ = 0 := by
    set D := ({1, 2, 3, 4, 6, 8, 9, 12} : Finset (ZMod 15))ᶜ
    have hc4 : ∀ a : ZMod 15,
        cyclotomicCoset 2 a = (Finset.range 4).image fun k ↦ (2 : ZMod 15) ^ k * a :=
      cyclotomicCoset_eq_image_range (by decide) (by decide)
    have hcos : IsUnionOfCyclotomicCosets 2 D := by
      rw [isUnionOfCyclotomicCosets_iff_forall_mul_mem]; decide
    have hDu : D ≠ Finset.univ := by decide
    have hreps : coprimeCosetReps 2 15 = {1, 7} := by decide
    have hb1 : definingSetBCHBound D = 4 :=
      definingSetBCHBound_eq_of_run (by decide) 1 13 (by decide)
    have hb7 : definingSetBCHBound (D.image ((7 : ZMod 15) * ·)) = 4 :=
      definingSetBCHBound_eq_of_run (by decide) 3 0 (by decide)
    have hle4 : boseDistance 2 D ≤ 4 := by
      refine (boseDistance_le_definingSetBCHBound_of_coprime (by decide) hcos hDu).trans ?_
      rw [hreps]; simp [hb1, hb7]
    rw [boseDistance_eq_sup_coprimeCosetReps (by decide) hcos, hreps] at hle4 ⊢
    simp only [hDu, ↓reduceIte] at hle4 ⊢
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun δ hδ ↦ ?_)
    split_ifs with hex
    · obtain ⟨a, ha, b, hEq⟩ := hex
      have hmem := Finset.le_sup (f := fun δ ↦
        if ∃ a ∈ ({1, 7} : Finset (ZMod 15)), ∃ b : ZMod 15,
          D.image (a * ·) = bchDefiningSet 2 δ b then δ else 0) hδ
      have hδ_le4 : δ ≤ 4 := by
        have hex' : ∃ a ∈ ({1, 7} : Finset (ZMod 15)), ∃ b : ZMod 15,
            D.image (a * ·) = bchDefiningSet 2 δ b := ⟨a, ha, b, hEq⟩
        simp only [hex', ↓reduceIte] at hmem
        exact hmem.trans hle4
      have hne : ∀ δ' ∈ Finset.range 5, ∀ a' ∈ ({1, 7} : Finset (ZMod 15)), ∀ b' : ZMod 15,
          D.image (a' * ·) ≠ bchDefiningSet 2 δ' b' := by
        dsimp [D]; simp only [bchDefiningSet_def, hc4]; decide
      exact absurd hEq (hne δ (Finset.mem_range.mpr (by omega)) a ha b)
    · exact Nat.zero_le _
  have hC_bose : codeBoseDistance L
      (fourierCyclicCode (ZMod 2) 15 α (polyModXn 15 (X * g.map (algebraMap (ZMod 2) L)))) = 0 := by
    have hmem' : idftPoly 15 α (polyModXn 15 (X * g.map (algebraMap (ZMod 2) L))) ∈
        Set.range (Polynomial.map (algebraMap (ZMod 2) L)) := by simpa [pow_one] using hf_mem
    have hdef : codeDefiningSet α
        (fourierCyclicCode (ZMod 2) 15 α (polyModXn 15 (X * g.map (algebraMap (ZMod 2) L)))) =
        ({1, 2, 3, 4, 6, 8, 9, 12} : Finset (ZMod 15))ᶜ := by
      rw [codeDefiningSet_fourierCyclicCode hnL hα (natDegree_polyModXn_lt _) hmem']
      have hmon15 : (X ^ 15 - 1 : (ZMod 2)[X]).Monic := by
        simpa only [C_1] using monic_X_pow_sub_C (1 : ZMod 2) (by decide)
      have hmap := Polynomial.map_modByMonic (algebraMap (ZMod 2) L) hmon15
        (p := X ^ 1 * binPoly Sg)
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_sub, Polynomial.map_one] at hmap
      rw [← polyModXn_def, ← polyModXn_def] at hmap
      have hf_bin : polyModXn 15 (X * g.map (algebraMap (ZMod 2) L)) =
          (binPoly (Sg.image fun i ↦ (i + 1) % 15)).map (algebraMap (ZMod 2) L) := by
        simpa only [pow_one, Polynomial.map_mul, Polynomial.map_X] using
          hmap.symm.trans (congrArg (Polynomial.map (algebraMap (ZMod 2) L))
            (polyModXn_X_pow_mul_binPoly (n := 15) 1 (S := Sg) (by decide)))
      rw [hf_bin]
      have h1 : polySupportZMod 15 ((binPoly (Sg.image fun i ↦ (i + 1) % 15)).map
          (algebraMap (ZMod 2) L)) =
          polySupportZMod 15 (binPoly (Sg.image fun i ↦ (i + 1) % 15)) := by
        ext z
        simp [mem_polySupportZMod, Polynomial.coeff_map]
      rw [h1, polySupportZMod_binPoly (fun i hi ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact Nat.mod_lt _ (by decide))]
      decide
    rw [fourierCyclicCode_def, cyclicCodeOfPoly_def,
      codeBoseDistance_eq_boseDistance hn hα (mPoly_dvd_X_pow_sub_one 15 _),
      ← cyclicCodeOfPoly_def, ← fourierCyclicCode_def, hdef, ZMod.card 2]
    exact hbose_compl
  have hthm := bchCode_hammingMinDist_eq_maxBCHBound_of_idftPoly_mem_range hn hα hα
    (natDegree_binPoly_lt (by decide) (by decide)) hg_dvd 1 hf_mem
  dsimp only at hthm
  have hδ_eq : 15 - g.natDegree = 4 := by rw [hg_deg]
  have hb_eq : ((g.natDegree + 1 + 1 : ℕ) : ZMod 15) = (13 : ZMod 15) := by
    rw [hg_deg]; decide
  rw [hδ_eq, hb_eq, ZMod.card 2, pow_one] at hthm
  have hC'_dim : Module.finrank (ZMod 2) (bchCode (ZMod 2) 15 α 4 13) = 10 := by
    rw [finrank_bchCode hn hα, ZMod.card 2]; decide
  have h_arith : supportApparentDist ({0, 1, 2, 3, 5, 7, 8, 11} : Finset (ZMod 15)) = 4 ∧
      ¬ (cyclotomicCoset 2 (7 : ZMod 15) ⊆ ({0, 1, 2, 3, 5, 7, 8, 11} : Finset (ZMod 15))) ∧
      ({0, 1, 2, 3, 5, 7, 8, 11} : Finset (ZMod 15)).image (· + (1 : ZMod 15)) =
        {1, 2, 3, 4, 6, 8, 9, 12} ∧
      IsUnionOfCyclotomicCosets 2 ({1, 2, 3, 4, 6, 8, 9, 12} : Finset (ZMod 15)) ∧
      ({1, 2, 3, 4, 6, 8, 9, 12} : Finset (ZMod 15)).card = 8 ∧
      supportApparentDist ({1, 2, 3, 4, 6, 8, 9, 12} : Finset (ZMod 15)) = 4 ∧
      ({1, 2, 3, 4, 5, 6, 8, 9, 10, 12} : Finset (ZMod 15))ᶜ =
        bchDefiningSet 2 4 (13 : ZMod 15) ∧
      ({1, 2, 3, 4, 5, 6, 8, 9, 10, 12} : Finset (ZMod 15)).card = 10 ∧
      supportApparentDist ({1, 2, 3, 4, 5, 6, 8, 9, 10, 12} : Finset (ZMod 15)) = 4 := by
    rw [isUnionOfCyclotomicCosets_iff_forall_mul_mem]
    decide
  rw [pow_one] at hC
  refine ⟨hg_dvd, hg_deg, happ_g, h_arith.1, h_arith.2.1, hnot_mem, h_arith.2.2.1,
    h_arith.2.2.2.1, h_arith.2.2.2.2.1, h_arith.2.2.2.2.2.1, by simpa [pow_one] using hf_mem,
    hC_dim, hC.1, by rw [hC.2.1, hg_deg], hbose_compl, hC_bose,
    h_arith.2.2.2.2.2.2.1, h_arith.2.2.2.2.2.2.2.1, h_arith.2.2.2.2.2.2.2.2,
    hthm.2.2.2.1, hC'_dim, hthm.2.1, hthm.2.2.1⟩

/-- **Example 29** (lines 645–651): for $q = 2, n = 15$ and any primitive $15$-th root of unity
`α : L`, the dimensional-extended BCH codes from Example 22 satisfy:
* from $C_2$ ($\dim 10$): $B_2(\alpha, 2, 0)$ ($\dim 14, d = \Delta = 2$) and
  $B_2(\alpha, 2, 3t)$ for $t = 1, 2, 3$ ($\dim 11, d = \Delta = 2$);
* from $C_3$ ($\dim 8$): $B_2(\alpha, 4, 13)$ ($\dim 10, d = \Delta = 4$);
* from $C_4$ ($\dim 8$): $B_2(\alpha, 4, 0)$ ($\dim 10, d = \Delta = 4$);
* discrepancy on line 650: $B_2(\alpha, 5, 11) = (\varphi^{-1}_{\alpha, h_2 h_3 h_5})$ has
  dimension $7$ (not $10$) and $d = \Delta = 5$, whereas
  $\varphi^{-1}_{\alpha, h_1 h_2 h_3 h_5} \notin \mathbb{F}_2[X]$. -/
theorem example_twenty_nine_n15 {L : Type*} [Field L] [Algebra (ZMod 2) L] {α : L}
    (hα : IsPrimitiveRoot α 15) :
    let h₁ : (ZMod 2)[X] := binPoly {1, 0}
    let h₂ : (ZMod 2)[X] := binPoly {2, 1, 0}
    let h₃ : (ZMod 2)[X] := binPoly {4, 1, 0}
    let h₅ : (ZMod 2)[X] := binPoly {4, 3, 2, 1, 0}
    let g₂ : (ZMod 2)[X] := binPoly {13, 12, 10, 9, 7, 6, 4, 3, 1, 0}
    let g₃ : (ZMod 2)[X] := binPoly {11, 8, 7, 5, 3, 2, 1, 0}
    let g₄ : (ZMod 2)[X] := binPoly {11, 10, 9, 8, 6, 4, 3, 0}
    let C₂ := fourierCyclicCode (ZMod 2) 15 α (polyModXn 15 (X * g₂.map (algebraMap (ZMod 2) L)))
    let C₃ := fourierCyclicCode (ZMod 2) 15 α (polyModXn 15 (X * g₃.map (algebraMap (ZMod 2) L)))
    let C₄ :=
      fourierCyclicCode (ZMod 2) 15 α (polyModXn 15 (X ^ 3 * g₄.map (algebraMap (ZMod 2) L)))
    let C' := fourierCyclicCode (ZMod 2) 15 α ((h₂ * h₃ * h₅).map (algebraMap (ZMod 2) L))
    let B₂_₀ := bchCode (ZMod 2) 15 α 2 0
    let B₂_₃ := bchCode (ZMod 2) 15 α 2 3
    let B₂_₆ := bchCode (ZMod 2) 15 α 2 6
    let B₂_₉ := bchCode (ZMod 2) 15 α 2 9
    let B₄_₁₃ := bchCode (ZMod 2) 15 α 4 13
    let B₄_₀ := bchCode (ZMod 2) 15 α 4 0
    let B₅_₁₁ := bchCode (ZMod 2) 15 α 5 11
    C₂ ≤ B₂_₀ ∧ Module.finrank (ZMod 2) B₂_₀ = 14 ∧
      (B₂_₀ : Set (Fin 15 → ZMod 2)).hammingMinDist = maxBCHBound L B₂_₀ ∧
      maxBCHBound L B₂_₀ = 2 ∧
    C₂ ≤ B₂_₃ ∧ Module.finrank (ZMod 2) B₂_₃ = 11 ∧
      (B₂_₃ : Set (Fin 15 → ZMod 2)).hammingMinDist = maxBCHBound L B₂_₃ ∧
      maxBCHBound L B₂_₃ = 2 ∧
    C₂ ≤ B₂_₆ ∧ Module.finrank (ZMod 2) B₂_₆ = 11 ∧
      (B₂_₆ : Set (Fin 15 → ZMod 2)).hammingMinDist = maxBCHBound L B₂_₆ ∧
      maxBCHBound L B₂_₆ = 2 ∧
    C₂ ≤ B₂_₉ ∧ Module.finrank (ZMod 2) B₂_₉ = 11 ∧
      (B₂_₉ : Set (Fin 15 → ZMod 2)).hammingMinDist = maxBCHBound L B₂_₉ ∧
      maxBCHBound L B₂_₉ = 2 ∧
    C₃ ≤ B₄_₁₃ ∧ Module.finrank (ZMod 2) B₄_₁₃ = 10 ∧
      (B₄_₁₃ : Set (Fin 15 → ZMod 2)).hammingMinDist = maxBCHBound L B₄_₁₃ ∧
      maxBCHBound L B₄_₁₃ = 4 ∧
    C₄ ≤ B₄_₀ ∧ Module.finrank (ZMod 2) B₄_₀ = 10 ∧
      (B₄_₀ : Set (Fin 15 → ZMod 2)).hammingMinDist = maxBCHBound L B₄_₀ ∧
      maxBCHBound L B₄_₀ = 4 ∧
    B₅_₁₁ = C' ∧
      Module.finrank (ZMod 2) B₅_₁₁ = 7 ∧
      (B₅_₁₁ : Set (Fin 15 → ZMod 2)).hammingMinDist = maxBCHBound L B₅_₁₁ ∧
      maxBCHBound L B₅_₁₁ = 5 ∧
    idftPoly 15 α ((h₁ * h₂ * h₃ * h₅).map (algebraMap (ZMod 2) L)) ∉
      Set.range (Polynomial.map (algebraMap (ZMod 2) L)) := by
  dsimp only
  have hn : ((15 : ℕ) : ZMod 2) ≠ 0 := by decide
  have hnL : ((15 : ℕ) : L) ≠ 0 := by
    rw [← map_natCast (algebraMap (ZMod 2) L) 15]
    exact (map_ne_zero (algebraMap (ZMod 2) L)).mpr hn
  have hmon15 : (X ^ 15 - 1 : (ZMod 2)[X]).Monic := by
    simpa only [C_1] using monic_X_pow_sub_C (1 : ZMod 2) (by decide)
  have hmul1235 : binPoly {1, 0} * binPoly {2, 1, 0} * binPoly {4, 1, 0} *
      binPoly {4, 3, 2, 1, 0} = binPoly {11, 10, 9, 8, 6, 4, 3, 0} := by
    have h12 : binPoly {1, 0} * binPoly {2, 1, 0} = binPoly {3, 0} := by
      rw [binPoly_mul_eq_binPoly_iff]; decide
    have h123 : binPoly {3, 0} * binPoly {4, 1, 0} = binPoly {7, 3, 1, 0} := by
      rw [binPoly_mul_eq_binPoly_iff]; decide
    rw [h12, h123, binPoly_mul_eq_binPoly_iff]; decide
  have hf'_eq : binPoly {2, 1, 0} * binPoly {4, 1, 0} * binPoly {4, 3, 2, 1, 0} =
      binPoly {10, 8, 5, 4, 2, 1, 0} := by
    have h23 : binPoly {2, 1, 0} * binPoly {4, 1, 0} = binPoly {6, 5, 4, 3, 0} := by
      rw [binPoly_mul_eq_binPoly_iff]; decide
    rw [h23, binPoly_mul_eq_binPoly_iff]; decide
  have hnot_1235 : idftPoly 15 α ((binPoly {1, 0} * binPoly {2, 1, 0} * binPoly {4, 1, 0} *
      binPoly {4, 3, 2, 1, 0}).map (algebraMap (ZMod 2) L)) ∉
      Set.range (Polynomial.map (algebraMap (ZMod 2) L)) := by
    rw [hmul1235]
    intro hmem
    have hcos := isUnionOfCyclotomicCosets_polySupportZMod_of_idftPoly_mem_range hn hα
      (by rw [Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod 2) L).injective]
          exact natDegree_binPoly_lt (by decide) (by decide)) hmem
    have h1 : polySupportZMod 15 ((binPoly {11, 10, 9, 8, 6, 4, 3, 0}).map
        (algebraMap (ZMod 2) L)) =
        polySupportZMod 15 (binPoly {11, 10, 9, 8, 6, 4, 3, 0}) := by
      ext z
      simp [mem_polySupportZMod, Polynomial.coeff_map]
    rw [h1, polySupportZMod_binPoly (by decide), ZMod.card 2,
      isUnionOfCyclotomicCosets_def] at hcos
    exact absurd hcos (by decide)
  let Sg2 : Finset ℕ := {13, 12, 10, 9, 7, 6, 4, 3, 1, 0}
  let Sg3 : Finset ℕ := {11, 8, 7, 5, 3, 2, 1, 0}
  let Sg4 : Finset ℕ := {11, 10, 9, 8, 6, 4, 3, 0}
  let Sf' : Finset ℕ := {10, 8, 5, 4, 2, 1, 0}
  have hg₂_eq : binPoly {2, 1, 0} * binPoly Sg2 = X ^ 15 - 1 := by
    rw [X_pow_sub_one_eq_binPoly (by decide), binPoly_mul_eq_binPoly_iff]; decide
  have hg₃_eq : binPoly {4, 1, 0} * binPoly Sg3 = X ^ 15 - 1 := by
    rw [X_pow_sub_one_eq_binPoly (by decide), binPoly_mul_eq_binPoly_iff]; decide
  have hg₄_eq : binPoly {4, 3, 0} * binPoly Sg4 = X ^ 15 - 1 := by
    rw [X_pow_sub_one_eq_binPoly (by decide), binPoly_mul_eq_binPoly_iff]; decide
  have hf'_dvd : binPoly Sf' ∣ X ^ 15 - 1 := by
    refine ⟨binPoly {1, 0} * binPoly {4, 3, 0}, ?_⟩
    rw [← hf'_eq]
    have hmul : binPoly {2, 1, 0} * binPoly {4, 1, 0} * binPoly {4, 3, 2, 1, 0} *
        (binPoly {1, 0} * binPoly {4, 3, 0}) =
        (binPoly {4, 1, 0} * binPoly Sg3) * 1 := by
      have hsub : binPoly {2, 1, 0} * binPoly {4, 3, 2, 1, 0} *
          (binPoly {1, 0} * binPoly {4, 3, 0}) = binPoly Sg3 := by
        have h1 : binPoly {1, 0} * binPoly {4, 3, 0} = binPoly {5, 3, 1, 0} := by
          rw [binPoly_mul_eq_binPoly_iff]; decide
        have h2 : binPoly {2, 1, 0} * binPoly {4, 3, 2, 1, 0} = binPoly {6, 4, 3, 2, 0} := by
          rw [binPoly_mul_eq_binPoly_iff]; decide
        rw [h1, h2, binPoly_mul_eq_binPoly_iff]; decide
      calc binPoly {2, 1, 0} * binPoly {4, 1, 0} * binPoly {4, 3, 2, 1, 0} *
            (binPoly {1, 0} * binPoly {4, 3, 0})
          = binPoly {4, 1, 0} * (binPoly {2, 1, 0} * binPoly {4, 3, 2, 1, 0} *
              (binPoly {1, 0} * binPoly {4, 3, 0})) := by ring
        _ = (binPoly {4, 1, 0} * binPoly Sg3) * 1 := by rw [hsub, mul_one]
    rw [hmul, mul_one, hg₃_eq]
  have hmem2 : idftPoly 15 α (polyModXn 15 (X ^ 1 * (binPoly Sg2).map (algebraMap (ZMod 2) L))) ∈
      Set.range (Polynomial.map (algebraMap (ZMod 2) L)) :=
    idftPoly_polyModXn_X_pow_mul_binPoly_mem_range hn hα (by decide) 1 (by
      rw [isUnionOfCyclotomicCosets_def]; decide)
  have hmem3 : idftPoly 15 α (polyModXn 15 (X ^ 1 * (binPoly Sg3).map (algebraMap (ZMod 2) L))) ∈
      Set.range (Polynomial.map (algebraMap (ZMod 2) L)) :=
    idftPoly_polyModXn_X_pow_mul_binPoly_mem_range hn hα (by decide) 1 (by
      rw [isUnionOfCyclotomicCosets_def]; decide)
  have hmem4 : idftPoly 15 α (polyModXn 15 (X ^ 3 * (binPoly Sg4).map (algebraMap (ZMod 2) L))) ∈
      Set.range (Polynomial.map (algebraMap (ZMod 2) L)) :=
    idftPoly_polyModXn_X_pow_mul_binPoly_mem_range hn hα (by decide) 3 (by
      rw [isUnionOfCyclotomicCosets_def]; decide)
  have hmem' : idftPoly 15 α (polyModXn 15 (X ^ 0 * (binPoly Sf').map (algebraMap (ZMod 2) L))) ∈
      Set.range (Polynomial.map (algebraMap (ZMod 2) L)) :=
    idftPoly_polyModXn_X_pow_mul_binPoly_mem_range hn hα (by decide) 0 (by
      rw [isUnionOfCyclotomicCosets_def]; decide)
  have hC2 := fourierCyclicCode_hammingMinDist_eq_maxBCHBound hnL hα hα
    (natDegree_binPoly_lt (by decide) (by decide)) ⟨binPoly {2, 1, 0}, by rw [mul_comm, hg₂_eq]⟩
    1 hmem2
  have hC3 := fourierCyclicCode_hammingMinDist_eq_maxBCHBound hnL hα hα
    (natDegree_binPoly_lt (by decide) (by decide)) ⟨binPoly {4, 1, 0}, by rw [mul_comm, hg₃_eq]⟩
    1 hmem3
  have hC4 := fourierCyclicCode_hammingMinDist_eq_maxBCHBound hnL hα hα
    (natDegree_binPoly_lt (by decide) (by decide)) ⟨binPoly {4, 3, 0}, by rw [mul_comm, hg₄_eq]⟩
    3 hmem4
  have hC' := fourierCyclicCode_hammingMinDist_eq_maxBCHBound hnL hα hα
    (natDegree_binPoly_lt (by decide) (by decide)) hf'_dvd 0 hmem'
  have hd2 : (binPoly Sg2).natDegree = 13 := by rw [natDegree_binPoly_eq_sup (by decide)]; decide
  have hd3 : (binPoly Sg3).natDegree = 11 := by rw [natDegree_binPoly_eq_sup (by decide)]; decide
  have hd4 : (binPoly Sg4).natDegree = 11 := by rw [natDegree_binPoly_eq_sup (by decide)]; decide
  have hd' : (binPoly Sf').natDegree = 10 := by rw [natDegree_binPoly_eq_sup (by decide)]; decide
  have hC2_min : (fourierCyclicCode (ZMod 2) 15 α
      (polyModXn 15 (X * (binPoly Sg2).map (algebraMap (ZMod 2) L))) :
      Set (Fin 15 → ZMod 2)).hammingMinDist = 2 := by
    rw [pow_one] at hC2; rw [hC2.1, hC2.2.1, hd2]
  have hC3_min : (fourierCyclicCode (ZMod 2) 15 α
      (polyModXn 15 (X * (binPoly Sg3).map (algebraMap (ZMod 2) L))) :
      Set (Fin 15 → ZMod 2)).hammingMinDist = 4 := by
    rw [pow_one] at hC3; rw [hC3.1, hC3.2.1, hd3]
  have hC4_min : (fourierCyclicCode (ZMod 2) 15 α
      (polyModXn 15 (X ^ 3 * (binPoly Sg4).map (algebraMap (ZMod 2) L))) :
      Set (Fin 15 → ZMod 2)).hammingMinDist = 4 := by
    rw [hC4.1, hC4.2.1, hd4]
  have hC2_bot : fourierCyclicCode (ZMod 2) 15 α
      (polyModXn 15 (X * (binPoly Sg2).map (algebraMap (ZMod 2) L))) ≠ ⊥ := fun h0 ↦ by
    have hdim := fourierCyclicCode_finrank_eq_polyWeight hnL hα hα
      (natDegree_binPoly_lt (by decide) (by decide)) 1 hmem2
    rw [pow_one] at hdim
    have hfz := congrArg (fun C : LinearCode (ZMod 2) (Fin 15) ↦ Module.finrank (ZMod 2) C) h0
    rw [hdim, finrank_bot, polyWeight_binPoly] at hfz
    exact absurd hfz (by decide)
  have hC3_bot : fourierCyclicCode (ZMod 2) 15 α
      (polyModXn 15 (X * (binPoly Sg3).map (algebraMap (ZMod 2) L))) ≠ ⊥ := fun h0 ↦ by
    have hdim := fourierCyclicCode_finrank_eq_polyWeight hnL hα hα
      (natDegree_binPoly_lt (by decide) (by decide)) 1 hmem3
    rw [pow_one] at hdim
    have hfz := congrArg (fun C : LinearCode (ZMod 2) (Fin 15) ↦ Module.finrank (ZMod 2) C) h0
    rw [hdim, finrank_bot, polyWeight_binPoly] at hfz
    exact absurd hfz (by decide)
  have hC4_bot : fourierCyclicCode (ZMod 2) 15 α
      (polyModXn 15 (X ^ 3 * (binPoly Sg4).map (algebraMap (ZMod 2) L))) ≠ ⊥ := fun h0 ↦ by
    have hdim := fourierCyclicCode_finrank_eq_polyWeight hnL hα hα
      (natDegree_binPoly_lt (by decide) (by decide)) 3 hmem4
    have hfz := congrArg (fun C : LinearCode (ZMod 2) (Fin 15) ↦ Module.finrank (ZMod 2) C) h0
    rw [hdim, finrank_bot, polyWeight_binPoly] at hfz
    exact absurd hfz (by decide)
  have hsupp_mod : ∀ (k : ℕ) {S : Finset ℕ}, (∀ i ∈ S, i < 15) →
      polySupportZMod 15 (polyModXn 15 (X ^ k * (binPoly S).map (algebraMap (ZMod 2) L))) =
        (S.image fun i ↦ (i + k) % 15).image (fun i : ℕ ↦ (i : ZMod 15)) :=
    fun k S hS ↦ by
      have hmap := Polynomial.map_modByMonic (algebraMap (ZMod 2) L) hmon15 (p := X ^ k * binPoly S)
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_sub, Polynomial.map_one] at hmap
      rw [← polyModXn_def, ← polyModXn_def] at hmap
      have hf_bin : polyModXn 15 (X ^ k * (binPoly S).map (algebraMap (ZMod 2) L)) =
          (binPoly (S.image fun i ↦ (i + k) % 15)).map (algebraMap (ZMod 2) L) :=
        hmap.symm.trans (congrArg (Polynomial.map (algebraMap (ZMod 2) L))
          (polyModXn_X_pow_mul_binPoly k hS))
      rw [hf_bin]
      have h1 : polySupportZMod 15 ((binPoly (S.image fun i ↦ (i + k) % 15)).map
          (algebraMap (ZMod 2) L)) =
          polySupportZMod 15 (binPoly (S.image fun i ↦ (i + k) % 15)) := by
        ext z
        simp [mem_polySupportZMod, Polynomial.coeff_map]
      rw [h1, polySupportZMod_binPoly (fun i hi ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact Nat.mod_lt _ (by decide))]
  have hle_2_0 : fourierCyclicCode (ZMod 2) 15 α
      (polyModXn 15 (X * (binPoly Sg2).map (algebraMap (ZMod 2) L))) ≤
      bchCode (ZMod 2) 15 α 2 0 := by
    refine fourierCyclicCode_le_bchCode hn hα (natDegree_polyModXn_lt _)
      (by simpa [pow_one] using hmem2) ?_
    rw [show X = (X ^ 1 : L[X]) from (pow_one X).symm, hsupp_mod 1 (by decide), ZMod.card 2,
      bchDefiningSet_def]
    decide
  have hle_2_3 : fourierCyclicCode (ZMod 2) 15 α
      (polyModXn 15 (X * (binPoly Sg2).map (algebraMap (ZMod 2) L))) ≤
      bchCode (ZMod 2) 15 α 2 3 := by
    refine fourierCyclicCode_le_bchCode hn hα (natDegree_polyModXn_lt _)
      (by simpa [pow_one] using hmem2) ?_
    rw [show X = (X ^ 1 : L[X]) from (pow_one X).symm, hsupp_mod 1 (by decide), ZMod.card 2,
      bchDefiningSet_def]
    decide
  have hle_2_6 : fourierCyclicCode (ZMod 2) 15 α
      (polyModXn 15 (X * (binPoly Sg2).map (algebraMap (ZMod 2) L))) ≤
      bchCode (ZMod 2) 15 α 2 6 := by
    refine fourierCyclicCode_le_bchCode hn hα (natDegree_polyModXn_lt _)
      (by simpa [pow_one] using hmem2) ?_
    rw [show X = (X ^ 1 : L[X]) from (pow_one X).symm, hsupp_mod 1 (by decide), ZMod.card 2,
      bchDefiningSet_def]
    decide
  have hle_2_9 : fourierCyclicCode (ZMod 2) 15 α
      (polyModXn 15 (X * (binPoly Sg2).map (algebraMap (ZMod 2) L))) ≤
      bchCode (ZMod 2) 15 α 2 9 := by
    refine fourierCyclicCode_le_bchCode hn hα (natDegree_polyModXn_lt _)
      (by simpa [pow_one] using hmem2) ?_
    rw [show X = (X ^ 1 : L[X]) from (pow_one X).symm, hsupp_mod 1 (by decide), ZMod.card 2,
      bchDefiningSet_def]
    decide
  have hle_4_13 : fourierCyclicCode (ZMod 2) 15 α
      (polyModXn 15 (X * (binPoly Sg3).map (algebraMap (ZMod 2) L))) ≤
      bchCode (ZMod 2) 15 α 4 13 := by
    refine fourierCyclicCode_le_bchCode hn hα (natDegree_polyModXn_lt _)
      (by simpa [pow_one] using hmem3) ?_
    rw [show X = (X ^ 1 : L[X]) from (pow_one X).symm, hsupp_mod 1 (by decide), ZMod.card 2,
      bchDefiningSet_def]
    decide
  have hle_4_0 : fourierCyclicCode (ZMod 2) 15 α
      (polyModXn 15 (X ^ 3 * (binPoly Sg4).map (algebraMap (ZMod 2) L))) ≤
      bchCode (ZMod 2) 15 α 4 0 := by
    refine fourierCyclicCode_le_bchCode hn hα (natDegree_polyModXn_lt _) hmem4 ?_
    rw [hsupp_mod 3 (by decide), ZMod.card 2, bchDefiningSet_def]
    decide
  have hB20 := bchCode_hammingMinDist_eq_maxBCHBound_of_subcode hn hα hC2_bot hle_2_0 hC2_min
    (by decide) (by rw [ZMod.card 2]; decide)
  have hB23 := bchCode_hammingMinDist_eq_maxBCHBound_of_subcode hn hα hC2_bot hle_2_3 hC2_min
    (by decide) (by rw [ZMod.card 2]; decide)
  have hB26 := bchCode_hammingMinDist_eq_maxBCHBound_of_subcode hn hα hC2_bot hle_2_6 hC2_min
    (by decide) (by rw [ZMod.card 2]; decide)
  have hB29 := bchCode_hammingMinDist_eq_maxBCHBound_of_subcode hn hα hC2_bot hle_2_9 hC2_min
    (by decide) (by rw [ZMod.card 2]; decide)
  have hB413 := bchCode_hammingMinDist_eq_maxBCHBound_of_subcode hn hα hC3_bot hle_4_13 hC3_min
    (by decide) (by rw [ZMod.card 2]; decide)
  have hB40 := bchCode_hammingMinDist_eq_maxBCHBound_of_subcode hn hα hC4_bot hle_4_0 hC4_min
    (by decide) (by rw [ZMod.card 2]; decide)
  have hB511_eq : bchCode (ZMod 2) 15 α 5 11 =
      fourierCyclicCode (ZMod 2) 15 α ((binPoly Sf').map (algebraMap (ZMod 2) L)) := by
    have hfix : polyModXn 15 (X ^ 0 * (binPoly Sf').map (algebraMap (ZMod 2) L)) =
        (binPoly Sf').map (algebraMap (ZMod 2) L) := by
      rw [pow_zero, one_mul, polyModXn_eq_self_of_natDegree_lt]
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod 2) L).injective]
      exact natDegree_binPoly_lt (by decide) (by decide)
    have hmem'' : idftPoly 15 α ((binPoly Sf').map (algebraMap (ZMod 2) L)) ∈
        Set.range (Polynomial.map (algebraMap (ZMod 2) L)) := hfix ▸ hmem'
    have hdeg' : ((binPoly Sf').map (algebraMap (ZMod 2) L)).natDegree < 15 := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod 2) L).injective]
      exact natDegree_binPoly_lt (by decide) (by decide)
    have hdef_eq : codeDefiningSet α (bchCode (ZMod 2) 15 α 5 11) =
        codeDefiningSet α
          (fourierCyclicCode (ZMod 2) 15 α ((binPoly Sf').map (algebraMap (ZMod 2) L))) := by
      rw [codeDefiningSet_bchCode hn hα, codeDefiningSet_fourierCyclicCode hnL hα hdeg' hmem'',
        ZMod.card 2, bchDefiningSet_def]
      have h1 : polySupportZMod 15 ((binPoly Sf').map (algebraMap (ZMod 2) L)) =
          polySupportZMod 15 (binPoly Sf') := by
        ext z
        simp [mem_polySupportZMod, Polynomial.coeff_map]
      rw [h1, polySupportZMod_binPoly (by decide)]
      decide
    ext c
    rw [mem_bchCode_iff hn hα, fourierCyclicCode_def, cyclicCodeOfPoly_def,
      mem_cyclicCodeOfGenPoly_iff_codeDefiningSet_subset hα (mPoly_dvd_X_pow_sub_one 15 _),
      ← cyclicCodeOfPoly_def, ← fourierCyclicCode_def, ← hdef_eq, codeDefiningSet_bchCode hn hα]
  have hB511_dim : Module.finrank (ZMod 2) (bchCode (ZMod 2) 15 α 5 11) = 7 := by
    rw [finrank_bchCode hn hα, ZMod.card 2]; decide
  have hB511_d : (bchCode (ZMod 2) 15 α 5 11 : Set (Fin 15 → ZMod 2)).hammingMinDist =
      maxBCHBound L (bchCode (ZMod 2) 15 α 5 11) ∧
      maxBCHBound L (bchCode (ZMod 2) 15 α 5 11) = 5 := by
    have hfix : polyModXn 15 (X ^ 0 * (binPoly Sf').map (algebraMap (ZMod 2) L)) =
        (binPoly Sf').map (algebraMap (ZMod 2) L) := by
      rw [pow_zero, one_mul, polyModXn_eq_self_of_natDegree_lt]
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod 2) L).injective]
      exact natDegree_binPoly_lt (by decide) (by decide)
    rw [hB511_eq]
    rw [hfix] at hC'
    exact ⟨hC'.1, by rw [hC'.2.1, hd']⟩
  refine ⟨hle_2_0, ?_, hB20.1, hB20.2,
    hle_2_3, ?_, hB23.1, hB23.2,
    hle_2_6, ?_, hB26.1, hB26.2,
    hle_2_9, ?_, hB29.1, hB29.2,
    hle_4_13, ?_, hB413.1, hB413.2,
    hle_4_0, ?_, hB40.1, hB40.2,
    by rw [hf'_eq]; exact hB511_eq, hB511_dim, hB511_d.1, hB511_d.2, hnot_1235⟩ <;>
  · rw [finrank_bchCode hn hα, ZMod.card 2]; decide

/-- **Example 30** (lines 653–657): for $q = 2, n = 21$ and any primitive $21$-st root of unity
`α : L`, the dimensional-extended BCH codes from Example 23 satisfy:
* from $C_2$ ($\dim 14$): $B_2(\alpha, 2, 0)$ ($\dim 20, d = \Delta = 2$);
* from $C_3$ ($\dim 12$): $B_2(\alpha, 3, 19)$ ($\dim 15, d = \Delta = 3$) and
  $B_2(\alpha, 3, 12)$ ($\dim 12, d = \Delta = 3$);
* from $C_4$ ($\dim 12$): $B_2(\alpha, 3, 15)$ ($\dim 12, d = \Delta = 3$) and
  $B_2(\alpha, 3, 1)$ ($\dim 15, d = \Delta = 3$);
* from $C_5$ ($\dim 8$): $B_2(\alpha, 6, 17)$ ($\dim 11, d = \Delta = 6$);
* from $C_6$ ($\dim 8$): $B_2(\alpha, 6, 0)$ ($\dim 11, d = \Delta = 6$);
* discrepancy on line 656: $C'_{23} = (\varphi^{-1}_{\alpha, h_1 h_3 h_5 h_6})$ equals
  $B_2(\alpha, 4, 13)$ ($\dim 10, d = \Delta = 5$), whereas $B_2(\alpha, 10, 17)$ has dimension
  $2$ (not $10$), and Theorem 24 gives $C'_{23} \le B_2(\alpha, 5, 17)$ of dimension $12$ with
  $d = \Delta = 5$. -/
theorem example_thirty_n21 {L : Type*} [Field L] [Algebra (ZMod 2) L] {α : L}
    (hα : IsPrimitiveRoot α 21) :
    let h₁ : (ZMod 2)[X] := binPoly {1, 0}
    let h₃ : (ZMod 2)[X] := binPoly {3, 1, 0}
    let h₅ : (ZMod 2)[X] := binPoly {6, 4, 2, 1, 0}
    let h₆ : (ZMod 2)[X] := binPoly {6, 5, 4, 2, 0}
    let g₂ : (ZMod 2)[X] := binPoly {19, 18, 16, 15, 13, 12, 10, 9, 7, 6, 4, 3, 1, 0}
    let g₃ : (ZMod 2)[X] := binPoly {18, 16, 15, 14, 11, 9, 8, 7, 4, 2, 1, 0}
    let g₄ : (ZMod 2)[X] := binPoly {18, 17, 16, 14, 11, 10, 9, 7, 4, 3, 2, 0}
    let g₅ : (ZMod 2)[X] := binPoly {15, 13, 10, 7, 6, 3, 1, 0}
    let g₆ : (ZMod 2)[X] := binPoly {15, 14, 12, 9, 8, 5, 2, 0}
    let C₂ := fourierCyclicCode (ZMod 2) 21 α (polyModXn 21 (X * g₂.map (algebraMap (ZMod 2) L)))
    let C₃ := fourierCyclicCode (ZMod 2) 21 α (g₃.map (algebraMap (ZMod 2) L))
    let C₄ :=
      fourierCyclicCode (ZMod 2) 21 α (polyModXn 21 (X ^ 3 * g₄.map (algebraMap (ZMod 2) L)))
    let C₅ := fourierCyclicCode (ZMod 2) 21 α (polyModXn 21 (X * g₅.map (algebraMap (ZMod 2) L)))
    let C₆ :=
      fourierCyclicCode (ZMod 2) 21 α (polyModXn 21 (X ^ 5 * g₆.map (algebraMap (ZMod 2) L)))
    let C'₂₃ := fourierCyclicCode (ZMod 2) 21 α ((h₁ * h₃ * h₅ * h₆).map (algebraMap (ZMod 2) L))
    let B₂_₀ := bchCode (ZMod 2) 21 α 2 0
    let B₃_₁₉ := bchCode (ZMod 2) 21 α 3 19
    let B₃_₁₂ := bchCode (ZMod 2) 21 α 3 12
    let B₃_₁₅ := bchCode (ZMod 2) 21 α 3 15
    let B₃_₁ := bchCode (ZMod 2) 21 α 3 1
    let B₆_₁₇ := bchCode (ZMod 2) 21 α 6 17
    let B₆_₀ := bchCode (ZMod 2) 21 α 6 0
    let B₄_₁₃ := bchCode (ZMod 2) 21 α 4 13
    let B₁₀_₁₇ := bchCode (ZMod 2) 21 α 10 17
    let B₅_₁₇ := bchCode (ZMod 2) 21 α 5 17
    C₂ ≤ B₂_₀ ∧ Module.finrank (ZMod 2) B₂_₀ = 20 ∧
      (B₂_₀ : Set (Fin 21 → ZMod 2)).hammingMinDist = maxBCHBound L B₂_₀ ∧
      maxBCHBound L B₂_₀ = 2 ∧
    C₃ ≤ B₃_₁₉ ∧ Module.finrank (ZMod 2) B₃_₁₉ = 15 ∧
      (B₃_₁₉ : Set (Fin 21 → ZMod 2)).hammingMinDist = maxBCHBound L B₃_₁₉ ∧
      maxBCHBound L B₃_₁₉ = 3 ∧
    C₃ ≤ B₃_₁₂ ∧ Module.finrank (ZMod 2) B₃_₁₂ = 12 ∧
      (B₃_₁₂ : Set (Fin 21 → ZMod 2)).hammingMinDist = maxBCHBound L B₃_₁₂ ∧
      maxBCHBound L B₃_₁₂ = 3 ∧
    C₄ ≤ B₃_₁₅ ∧ Module.finrank (ZMod 2) B₃_₁₅ = 12 ∧
      (B₃_₁₅ : Set (Fin 21 → ZMod 2)).hammingMinDist = maxBCHBound L B₃_₁₅ ∧
      maxBCHBound L B₃_₁₅ = 3 ∧
    C₄ ≤ B₃_₁ ∧ Module.finrank (ZMod 2) B₃_₁ = 15 ∧
      (B₃_₁ : Set (Fin 21 → ZMod 2)).hammingMinDist = maxBCHBound L B₃_₁ ∧
      maxBCHBound L B₃_₁ = 3 ∧
    C₅ ≤ B₆_₁₇ ∧ Module.finrank (ZMod 2) B₆_₁₇ = 11 ∧
      (B₆_₁₇ : Set (Fin 21 → ZMod 2)).hammingMinDist = maxBCHBound L B₆_₁₇ ∧
      maxBCHBound L B₆_₁₇ = 6 ∧
    C₆ ≤ B₆_₀ ∧ Module.finrank (ZMod 2) B₆_₀ = 11 ∧
      (B₆_₀ : Set (Fin 21 → ZMod 2)).hammingMinDist = maxBCHBound L B₆_₀ ∧
      maxBCHBound L B₆_₀ = 6 ∧
    C'₂₃ = B₄_₁₃ ∧ Module.finrank (ZMod 2) C'₂₃ = 10 ∧
      (C'₂₃ : Set (Fin 21 → ZMod 2)).hammingMinDist = maxBCHBound L C'₂₃ ∧
      maxBCHBound L C'₂₃ = 5 ∧
    Module.finrank (ZMod 2) B₁₀_₁₇ = 2 ∧
    C'₂₃ ≤ B₅_₁₇ ∧ Module.finrank (ZMod 2) B₅_₁₇ = 12 ∧
      (B₅_₁₇ : Set (Fin 21 → ZMod 2)).hammingMinDist = maxBCHBound L B₅_₁₇ ∧
      maxBCHBound L B₅_₁₇ = 5 := by
  dsimp only
  have hn : ((21 : ℕ) : ZMod 2) ≠ 0 := by decide
  have hnL : ((21 : ℕ) : L) ≠ 0 := by
    rw [← map_natCast (algebraMap (ZMod 2) L) 21]
    exact (map_ne_zero (algebraMap (ZMod 2) L)).mpr hn
  have hc6 : ∀ a : ZMod 21,
      cyclotomicCoset 2 a = (Finset.range 6).image fun k ↦ (2 : ZMod 21) ^ k * a :=
    cyclotomicCoset_eq_image_range (by decide) (by decide)
  have hmon21 : (X ^ 21 - 1 : (ZMod 2)[X]).Monic := by
    simpa only [C_1] using monic_X_pow_sub_C (1 : ZMod 2) (by decide)
  let Sg2 : Finset ℕ := {19, 18, 16, 15, 13, 12, 10, 9, 7, 6, 4, 3, 1, 0}
  let Sg3 : Finset ℕ := {18, 16, 15, 14, 11, 9, 8, 7, 4, 2, 1, 0}
  let Sg4 : Finset ℕ := {18, 17, 16, 14, 11, 10, 9, 7, 4, 3, 2, 0}
  let Sg5 : Finset ℕ := {15, 13, 10, 7, 6, 3, 1, 0}
  let Sg6 : Finset ℕ := {15, 14, 12, 9, 8, 5, 2, 0}
  let Sf' : Finset ℕ := {16, 12, 11, 8, 6, 4, 3, 2, 1, 0}
  have hf'_eq : binPoly {1, 0} * binPoly {3, 1, 0} * binPoly {6, 4, 2, 1, 0} *
      binPoly {6, 5, 4, 2, 0} = binPoly Sf' := by
    have h13 : binPoly {1, 0} * binPoly {3, 1, 0} = binPoly {4, 3, 2, 0} := by
      rw [binPoly_mul_eq_binPoly_iff]; decide
    have h56 : binPoly {6, 4, 2, 1, 0} * binPoly {6, 5, 4, 2, 0} =
        binPoly {12, 11, 9, 8, 6, 4, 3, 1, 0} := by
      rw [binPoly_mul_eq_binPoly_iff]; decide
    rw [mul_assoc (binPoly {1, 0} * binPoly {3, 1, 0}), h13, h56, binPoly_mul_eq_binPoly_iff]
    decide
  have hg₂_eq : binPoly {2, 1, 0} * binPoly Sg2 = X ^ 21 - 1 := by
    rw [X_pow_sub_one_eq_binPoly (by decide), binPoly_mul_eq_binPoly_iff]; decide
  have hg₃_eq : binPoly {3, 1, 0} * binPoly Sg3 = X ^ 21 - 1 := by
    rw [X_pow_sub_one_eq_binPoly (by decide), binPoly_mul_eq_binPoly_iff]; decide
  have hg₄_eq : binPoly {3, 2, 0} * binPoly Sg4 = X ^ 21 - 1 := by
    rw [X_pow_sub_one_eq_binPoly (by decide), binPoly_mul_eq_binPoly_iff]; decide
  have hg₅_eq : binPoly {6, 4, 2, 1, 0} * binPoly Sg5 = X ^ 21 - 1 := by
    rw [X_pow_sub_one_eq_binPoly (by decide), binPoly_mul_eq_binPoly_iff]; decide
  have hg₆_eq : binPoly {6, 5, 4, 2, 0} * binPoly Sg6 = X ^ 21 - 1 := by
    rw [X_pow_sub_one_eq_binPoly (by decide), binPoly_mul_eq_binPoly_iff]; decide
  have hf'_dvd : binPoly Sf' ∣ X ^ 21 - 1 := by
    refine ⟨binPoly {2, 1, 0} * binPoly {3, 2, 0}, ?_⟩
    have hmul : binPoly Sf' * (binPoly {2, 1, 0} * binPoly {3, 2, 0}) = binPoly {21, 0} := by
      have h24 : binPoly {2, 1, 0} * binPoly {3, 2, 0} = binPoly {5, 1, 0} := by
        rw [binPoly_mul_eq_binPoly_iff]; decide
      rw [h24, binPoly_mul_eq_binPoly_iff]; decide
    rw [hmul, ← X_pow_sub_one_eq_binPoly (by decide)]
  have hmem2 : idftPoly 21 α (polyModXn 21 (X ^ 1 * (binPoly Sg2).map (algebraMap (ZMod 2) L))) ∈
      Set.range (Polynomial.map (algebraMap (ZMod 2) L)) :=
    idftPoly_polyModXn_X_pow_mul_binPoly_mem_range hn hα (by decide) 1 (by
      rw [isUnionOfCyclotomicCosets_def]; simp_rw [hc6]; decide)
  have hmem3 : idftPoly 21 α (polyModXn 21 (X ^ 0 * (binPoly Sg3).map (algebraMap (ZMod 2) L))) ∈
      Set.range (Polynomial.map (algebraMap (ZMod 2) L)) :=
    idftPoly_polyModXn_X_pow_mul_binPoly_mem_range hn hα (by decide) 0 (by
      rw [isUnionOfCyclotomicCosets_def]; simp_rw [hc6]; decide)
  have hmem4 : idftPoly 21 α (polyModXn 21 (X ^ 3 * (binPoly Sg4).map (algebraMap (ZMod 2) L))) ∈
      Set.range (Polynomial.map (algebraMap (ZMod 2) L)) :=
    idftPoly_polyModXn_X_pow_mul_binPoly_mem_range hn hα (by decide) 3 (by
      rw [isUnionOfCyclotomicCosets_def]; simp_rw [hc6]; decide)
  have hmem5 : idftPoly 21 α (polyModXn 21 (X ^ 1 * (binPoly Sg5).map (algebraMap (ZMod 2) L))) ∈
      Set.range (Polynomial.map (algebraMap (ZMod 2) L)) :=
    idftPoly_polyModXn_X_pow_mul_binPoly_mem_range hn hα (by decide) 1 (by
      rw [isUnionOfCyclotomicCosets_def]; simp_rw [hc6]; decide)
  have hmem6 : idftPoly 21 α (polyModXn 21 (X ^ 5 * (binPoly Sg6).map (algebraMap (ZMod 2) L))) ∈
      Set.range (Polynomial.map (algebraMap (ZMod 2) L)) :=
    idftPoly_polyModXn_X_pow_mul_binPoly_mem_range hn hα (by decide) 5 (by
      rw [isUnionOfCyclotomicCosets_def]; simp_rw [hc6]; decide)
  have hmem' : idftPoly 21 α (polyModXn 21 (X ^ 0 * (binPoly Sf').map (algebraMap (ZMod 2) L))) ∈
      Set.range (Polynomial.map (algebraMap (ZMod 2) L)) :=
    idftPoly_polyModXn_X_pow_mul_binPoly_mem_range hn hα (by decide) 0 (by
      rw [isUnionOfCyclotomicCosets_def]; simp_rw [hc6]; decide)
  have hfix3 : polyModXn 21 (X ^ 0 * (binPoly Sg3).map (algebraMap (ZMod 2) L)) =
      (binPoly Sg3).map (algebraMap (ZMod 2) L) := by
    rw [pow_zero, one_mul, polyModXn_eq_self_of_natDegree_lt]
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod 2) L).injective]
    exact natDegree_binPoly_lt (by decide) (by decide)
  have hfix' : polyModXn 21 (X ^ 0 * (binPoly Sf').map (algebraMap (ZMod 2) L)) =
      (binPoly Sf').map (algebraMap (ZMod 2) L) := by
    rw [pow_zero, one_mul, polyModXn_eq_self_of_natDegree_lt]
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod 2) L).injective]
    exact natDegree_binPoly_lt (by decide) (by decide)
  have hC2 := fourierCyclicCode_hammingMinDist_eq_maxBCHBound hnL hα hα
    (natDegree_binPoly_lt (by decide) (by decide)) ⟨binPoly {2, 1, 0}, by rw [mul_comm, hg₂_eq]⟩
    1 hmem2
  have hC3 := fourierCyclicCode_hammingMinDist_eq_maxBCHBound hnL hα hα
    (natDegree_binPoly_lt (by decide) (by decide)) ⟨binPoly {3, 1, 0}, by rw [mul_comm, hg₃_eq]⟩
    0 hmem3
  have hC4 := fourierCyclicCode_hammingMinDist_eq_maxBCHBound hnL hα hα
    (natDegree_binPoly_lt (by decide) (by decide)) ⟨binPoly {3, 2, 0}, by rw [mul_comm, hg₄_eq]⟩
    3 hmem4
  have hC5 := fourierCyclicCode_hammingMinDist_eq_maxBCHBound hnL hα hα
    (natDegree_binPoly_lt (by decide) (by decide))
    ⟨binPoly {6, 4, 2, 1, 0}, by rw [mul_comm, hg₅_eq]⟩ 1 hmem5
  have hC6 := fourierCyclicCode_hammingMinDist_eq_maxBCHBound hnL hα hα
    (natDegree_binPoly_lt (by decide) (by decide))
    ⟨binPoly {6, 5, 4, 2, 0}, by rw [mul_comm, hg₆_eq]⟩ 5 hmem6
  have hC' := fourierCyclicCode_hammingMinDist_eq_maxBCHBound hnL hα hα
    (natDegree_binPoly_lt (by decide) (by decide)) hf'_dvd 0 hmem'
  have hd2 : (binPoly Sg2).natDegree = 19 := by rw [natDegree_binPoly_eq_sup (by decide)]; decide
  have hd3 : (binPoly Sg3).natDegree = 18 := by rw [natDegree_binPoly_eq_sup (by decide)]; decide
  have hd4 : (binPoly Sg4).natDegree = 18 := by rw [natDegree_binPoly_eq_sup (by decide)]; decide
  have hd5 : (binPoly Sg5).natDegree = 15 := by rw [natDegree_binPoly_eq_sup (by decide)]; decide
  have hd6 : (binPoly Sg6).natDegree = 15 := by rw [natDegree_binPoly_eq_sup (by decide)]; decide
  have hd' : (binPoly Sf').natDegree = 16 := by rw [natDegree_binPoly_eq_sup (by decide)]; decide
  rw [pow_one] at hC2 hC5
  rw [hfix3] at hC3
  rw [hfix'] at hC'
  have hC2_min : (fourierCyclicCode (ZMod 2) 21 α
      (polyModXn 21 (X * (binPoly Sg2).map (algebraMap (ZMod 2) L))) :
      Set (Fin 21 → ZMod 2)).hammingMinDist = 2 := by rw [hC2.1, hC2.2.1, hd2]
  have hC3_min : (fourierCyclicCode (ZMod 2) 21 α ((binPoly Sg3).map (algebraMap (ZMod 2) L)) :
      Set (Fin 21 → ZMod 2)).hammingMinDist = 3 := by rw [hC3.1, hC3.2.1, hd3]
  have hC4_min : (fourierCyclicCode (ZMod 2) 21 α
      (polyModXn 21 (X ^ 3 * (binPoly Sg4).map (algebraMap (ZMod 2) L))) :
      Set (Fin 21 → ZMod 2)).hammingMinDist = 3 := by rw [hC4.1, hC4.2.1, hd4]
  have hC5_min : (fourierCyclicCode (ZMod 2) 21 α
      (polyModXn 21 (X * (binPoly Sg5).map (algebraMap (ZMod 2) L))) :
      Set (Fin 21 → ZMod 2)).hammingMinDist = 6 := by rw [hC5.1, hC5.2.1, hd5]
  have hC6_min : (fourierCyclicCode (ZMod 2) 21 α
      (polyModXn 21 (X ^ 5 * (binPoly Sg6).map (algebraMap (ZMod 2) L))) :
      Set (Fin 21 → ZMod 2)).hammingMinDist = 6 := by rw [hC6.1, hC6.2.1, hd6]
  have hC2_bot : fourierCyclicCode (ZMod 2) 21 α
      (polyModXn 21 (X * (binPoly Sg2).map (algebraMap (ZMod 2) L))) ≠ ⊥ := fun h0 ↦ by
    have hdim := fourierCyclicCode_finrank_eq_polyWeight hnL hα hα
      (natDegree_binPoly_lt (by decide) (by decide)) 1 hmem2
    rw [pow_one] at hdim
    have hfz := congrArg (fun C : LinearCode (ZMod 2) (Fin 21) ↦ Module.finrank (ZMod 2) C) h0
    rw [hdim, finrank_bot, polyWeight_binPoly] at hfz
    exact absurd hfz (by decide)
  have hC3_bot : fourierCyclicCode (ZMod 2) 21 α ((binPoly Sg3).map (algebraMap (ZMod 2) L)) ≠ ⊥ :=
    fun h0 ↦ by
      have hdim := fourierCyclicCode_finrank_eq_polyWeight hnL hα hα
        (natDegree_binPoly_lt (by decide) (by decide)) 0 hmem3
      rw [hfix3] at hdim
      have hfz := congrArg (fun C : LinearCode (ZMod 2) (Fin 21) ↦ Module.finrank (ZMod 2) C) h0
      rw [hdim, finrank_bot, polyWeight_binPoly] at hfz
      exact absurd hfz (by decide)
  have hC4_bot : fourierCyclicCode (ZMod 2) 21 α
      (polyModXn 21 (X ^ 3 * (binPoly Sg4).map (algebraMap (ZMod 2) L))) ≠ ⊥ := fun h0 ↦ by
    have hdim := fourierCyclicCode_finrank_eq_polyWeight hnL hα hα
      (natDegree_binPoly_lt (by decide) (by decide)) 3 hmem4
    have hfz := congrArg (fun C : LinearCode (ZMod 2) (Fin 21) ↦ Module.finrank (ZMod 2) C) h0
    rw [hdim, finrank_bot, polyWeight_binPoly] at hfz
    exact absurd hfz (by decide)
  have hC5_bot : fourierCyclicCode (ZMod 2) 21 α
      (polyModXn 21 (X * (binPoly Sg5).map (algebraMap (ZMod 2) L))) ≠ ⊥ := fun h0 ↦ by
    have hdim := fourierCyclicCode_finrank_eq_polyWeight hnL hα hα
      (natDegree_binPoly_lt (by decide) (by decide)) 1 hmem5
    rw [pow_one] at hdim
    have hfz := congrArg (fun C : LinearCode (ZMod 2) (Fin 21) ↦ Module.finrank (ZMod 2) C) h0
    rw [hdim, finrank_bot, polyWeight_binPoly] at hfz
    exact absurd hfz (by decide)
  have hC6_bot : fourierCyclicCode (ZMod 2) 21 α
      (polyModXn 21 (X ^ 5 * (binPoly Sg6).map (algebraMap (ZMod 2) L))) ≠ ⊥ := fun h0 ↦ by
    have hdim := fourierCyclicCode_finrank_eq_polyWeight hnL hα hα
      (natDegree_binPoly_lt (by decide) (by decide)) 5 hmem6
    have hfz := congrArg (fun C : LinearCode (ZMod 2) (Fin 21) ↦ Module.finrank (ZMod 2) C) h0
    rw [hdim, finrank_bot, polyWeight_binPoly] at hfz
    exact absurd hfz (by decide)
  have hsupp_mod : ∀ (k : ℕ) {S : Finset ℕ}, (∀ i ∈ S, i < 21) →
      polySupportZMod 21 (polyModXn 21 (X ^ k * (binPoly S).map (algebraMap (ZMod 2) L))) =
        (S.image fun i ↦ (i + k) % 21).image (fun i : ℕ ↦ (i : ZMod 21)) :=
    fun k S hS ↦ by
      have hmap := Polynomial.map_modByMonic (algebraMap (ZMod 2) L) hmon21 (p := X ^ k * binPoly S)
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_sub, Polynomial.map_one] at hmap
      rw [← polyModXn_def, ← polyModXn_def] at hmap
      have hf_bin : polyModXn 21 (X ^ k * (binPoly S).map (algebraMap (ZMod 2) L)) =
          (binPoly (S.image fun i ↦ (i + k) % 21)).map (algebraMap (ZMod 2) L) :=
        hmap.symm.trans (congrArg (Polynomial.map (algebraMap (ZMod 2) L))
          (polyModXn_X_pow_mul_binPoly k hS))
      rw [hf_bin]
      have h1 : polySupportZMod 21 ((binPoly (S.image fun i ↦ (i + k) % 21)).map
          (algebraMap (ZMod 2) L)) =
          polySupportZMod 21 (binPoly (S.image fun i ↦ (i + k) % 21)) := by
        ext z
        simp [mem_polySupportZMod, Polynomial.coeff_map]
      rw [h1, polySupportZMod_binPoly (fun i hi ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact Nat.mod_lt _ (by decide))]
  have hsupp3 : polySupportZMod 21 ((binPoly Sg3).map (algebraMap (ZMod 2) L)) =
      Sg3.image (fun i : ℕ ↦ (i : ZMod 21)) := by
    have h1 : polySupportZMod 21 ((binPoly Sg3).map (algebraMap (ZMod 2) L)) =
        polySupportZMod 21 (binPoly Sg3) := by
      ext z
      simp [mem_polySupportZMod, Polynomial.coeff_map]
    rw [h1, polySupportZMod_binPoly (by decide)]
  have hsupp' : polySupportZMod 21 ((binPoly Sf').map (algebraMap (ZMod 2) L)) =
      Sf'.image (fun i : ℕ ↦ (i : ZMod 21)) := by
    have h1 : polySupportZMod 21 ((binPoly Sf').map (algebraMap (ZMod 2) L)) =
        polySupportZMod 21 (binPoly Sf') := by
      ext z
      simp [mem_polySupportZMod, Polynomial.coeff_map]
    rw [h1, polySupportZMod_binPoly (by decide)]
  have hle_2_0 : fourierCyclicCode (ZMod 2) 21 α
      (polyModXn 21 (X * (binPoly Sg2).map (algebraMap (ZMod 2) L))) ≤
      bchCode (ZMod 2) 21 α 2 0 := by
    refine fourierCyclicCode_le_bchCode hn hα (natDegree_polyModXn_lt _)
      (by simpa [pow_one] using hmem2) ?_
    rw [show X = (X ^ 1 : L[X]) from (pow_one X).symm, hsupp_mod 1 (by decide), ZMod.card 2,
      bchDefiningSet_def]; simp_rw [hc6]; decide
  have hle_3_19 : fourierCyclicCode (ZMod 2) 21 α ((binPoly Sg3).map (algebraMap (ZMod 2) L)) ≤
      bchCode (ZMod 2) 21 α 3 19 := by
    refine fourierCyclicCode_le_bchCode hn hα
      (by rw [Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod 2) L).injective]
          exact natDegree_binPoly_lt (by decide) (by decide))
      (hfix3 ▸ hmem3) ?_
    rw [hsupp3, ZMod.card 2, bchDefiningSet_def]; simp_rw [hc6]; decide
  have hle_3_12 : fourierCyclicCode (ZMod 2) 21 α ((binPoly Sg3).map (algebraMap (ZMod 2) L)) ≤
      bchCode (ZMod 2) 21 α 3 12 := by
    refine fourierCyclicCode_le_bchCode hn hα
      (by rw [Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod 2) L).injective]
          exact natDegree_binPoly_lt (by decide) (by decide))
      (hfix3 ▸ hmem3) ?_
    rw [hsupp3, ZMod.card 2, bchDefiningSet_def]; simp_rw [hc6]; decide
  have hle_3_15 : fourierCyclicCode (ZMod 2) 21 α
      (polyModXn 21 (X ^ 3 * (binPoly Sg4).map (algebraMap (ZMod 2) L))) ≤
      bchCode (ZMod 2) 21 α 3 15 := by
    refine fourierCyclicCode_le_bchCode hn hα (natDegree_polyModXn_lt _) hmem4 ?_
    rw [hsupp_mod 3 (by decide), ZMod.card 2, bchDefiningSet_def]; simp_rw [hc6]; decide
  have hle_3_1 : fourierCyclicCode (ZMod 2) 21 α
      (polyModXn 21 (X ^ 3 * (binPoly Sg4).map (algebraMap (ZMod 2) L))) ≤
      bchCode (ZMod 2) 21 α 3 1 := by
    refine fourierCyclicCode_le_bchCode hn hα (natDegree_polyModXn_lt _) hmem4 ?_
    rw [hsupp_mod 3 (by decide), ZMod.card 2, bchDefiningSet_def]; simp_rw [hc6]; decide
  have hle_6_17 : fourierCyclicCode (ZMod 2) 21 α
      (polyModXn 21 (X * (binPoly Sg5).map (algebraMap (ZMod 2) L))) ≤
      bchCode (ZMod 2) 21 α 6 17 := by
    refine fourierCyclicCode_le_bchCode hn hα (natDegree_polyModXn_lt _)
      (by simpa [pow_one] using hmem5) ?_
    rw [show X = (X ^ 1 : L[X]) from (pow_one X).symm, hsupp_mod 1 (by decide), ZMod.card 2,
      bchDefiningSet_def]; simp_rw [hc6]; decide
  have hle_6_0 : fourierCyclicCode (ZMod 2) 21 α
      (polyModXn 21 (X ^ 5 * (binPoly Sg6).map (algebraMap (ZMod 2) L))) ≤
      bchCode (ZMod 2) 21 α 6 0 := by
    refine fourierCyclicCode_le_bchCode hn hα (natDegree_polyModXn_lt _) hmem6 ?_
    rw [hsupp_mod 5 (by decide), ZMod.card 2, bchDefiningSet_def]; simp_rw [hc6]; decide
  have hB20 := bchCode_hammingMinDist_eq_maxBCHBound_of_subcode hn hα hC2_bot hle_2_0 hC2_min
    (by decide) (by rw [ZMod.card 2, bchDefiningSet_def]; simp_rw [hc6]; decide)
  have hB319 := bchCode_hammingMinDist_eq_maxBCHBound_of_subcode hn hα hC3_bot hle_3_19 hC3_min
    (by decide) (by rw [ZMod.card 2, bchDefiningSet_def]; simp_rw [hc6]; decide)
  have hB312 := bchCode_hammingMinDist_eq_maxBCHBound_of_subcode hn hα hC3_bot hle_3_12 hC3_min
    (by decide) (by rw [ZMod.card 2, bchDefiningSet_def]; simp_rw [hc6]; decide)
  have hB315 := bchCode_hammingMinDist_eq_maxBCHBound_of_subcode hn hα hC4_bot hle_3_15 hC4_min
    (by decide) (by rw [ZMod.card 2, bchDefiningSet_def]; simp_rw [hc6]; decide)
  have hB31 := bchCode_hammingMinDist_eq_maxBCHBound_of_subcode hn hα hC4_bot hle_3_1 hC4_min
    (by decide) (by rw [ZMod.card 2, bchDefiningSet_def]; simp_rw [hc6]; decide)
  have hB617 := bchCode_hammingMinDist_eq_maxBCHBound_of_subcode hn hα hC5_bot hle_6_17 hC5_min
    (by decide) (by rw [ZMod.card 2, bchDefiningSet_def]; simp_rw [hc6]; decide)
  have hB60 := bchCode_hammingMinDist_eq_maxBCHBound_of_subcode hn hα hC6_bot hle_6_0 hC6_min
    (by decide) (by rw [ZMod.card 2, bchDefiningSet_def]; simp_rw [hc6]; decide)
  have hC'_eq_B413 : fourierCyclicCode (ZMod 2) 21 α ((binPoly Sf').map (algebraMap (ZMod 2) L)) =
      bchCode (ZMod 2) 21 α 4 13 := by
    have hmem'' : idftPoly 21 α ((binPoly Sf').map (algebraMap (ZMod 2) L)) ∈
        Set.range (Polynomial.map (algebraMap (ZMod 2) L)) := hfix' ▸ hmem'
    have hdeg' : ((binPoly Sf').map (algebraMap (ZMod 2) L)).natDegree < 21 := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod 2) L).injective]
      exact natDegree_binPoly_lt (by decide) (by decide)
    have hdef_eq : codeDefiningSet α
        (fourierCyclicCode (ZMod 2) 21 α ((binPoly Sf').map (algebraMap (ZMod 2) L))) =
        codeDefiningSet α (bchCode (ZMod 2) 21 α 4 13) := by
      rw [codeDefiningSet_fourierCyclicCode hnL hα hdeg' hmem'', codeDefiningSet_bchCode hn hα,
        hsupp', ZMod.card 2, bchDefiningSet_def]; simp_rw [hc6]; decide
    ext c
    rw [mem_bchCode_iff hn hα, fourierCyclicCode_def, cyclicCodeOfPoly_def,
      mem_cyclicCodeOfGenPoly_iff_codeDefiningSet_subset hα (mPoly_dvd_X_pow_sub_one 21 _),
      ← cyclicCodeOfPoly_def, ← fourierCyclicCode_def, hdef_eq, codeDefiningSet_bchCode hn hα]
  have hC'_dim : Module.finrank (ZMod 2)
      (fourierCyclicCode (ZMod 2) 21 α ((binPoly Sf').map (algebraMap (ZMod 2) L))) = 10 := by
    have hdim := fourierCyclicCode_finrank_eq_polyWeight hnL hα hα
      (natDegree_binPoly_lt (by decide) (by decide)) 0 hmem'
    rwa [hfix', polyWeight_binPoly] at hdim
  have hthm' := bchCode_hammingMinDist_eq_maxBCHBound_of_idftPoly_mem_range hn hα hα
    (natDegree_binPoly_lt (by decide) (by decide)) hf'_dvd 0 hmem'
  dsimp only at hthm'
  have hδ'_eq : 21 - (binPoly Sf').natDegree = 5 := by rw [hd']
  have hb'_eq : (((binPoly Sf').natDegree + 0 + 1 : ℕ) : ZMod 21) = (17 : ZMod 21) := by
    rw [hd']; decide
  rw [hδ'_eq, hb'_eq, ZMod.card 2, hfix'] at hthm'
  have hB1017_dim : Module.finrank (ZMod 2) (bchCode (ZMod 2) 21 α 10 17) = 2 := by
    rw [finrank_bchCode hn hα, ZMod.card 2, bchDefiningSet_def]; simp_rw [hc6]; decide
  have hB517_dim : Module.finrank (ZMod 2) (bchCode (ZMod 2) 21 α 5 17) = 12 := by
    rw [finrank_bchCode hn hα, ZMod.card 2, bchDefiningSet_def]; simp_rw [hc6]; decide
  rw [hf'_eq]
  refine ⟨hle_2_0, ?_, hB20.1, hB20.2,
    hle_3_19, ?_, hB319.1, hB319.2,
    hle_3_12, ?_, hB312.1, hB312.2,
    hle_3_15, ?_, hB315.1, hB315.2,
    hle_3_1, ?_, hB31.1, hB31.2,
    hle_6_17, ?_, hB617.1, hB617.2,
    hle_6_0, ?_, hB60.1, hB60.2,
    hC'_eq_B413, hC'_dim, hC'.1, by rw [hC'.2.1, hd'],
    hB1017_dim, hthm'.2.2.2.1, hB517_dim, hthm'.2.1, hthm'.2.2.1⟩ <;>
  · rw [finrank_bchCode hn hα, ZMod.card 2, bchDefiningSet_def]; simp_rw [hc6]; decide

/-- **Example 31** (lines 662–664): for $q = 2, n = 33$, and a primitive $33$-rd root of unity
`α : L` with $\alpha^{10} + \alpha^7 + \alpha^5 + \alpha^3 + 1 = 0$, the product
$g = \min(\alpha)\min(\alpha^3)\min(\alpha^5) = \sum_{k=0}^{10} X^{3k}$ satisfies
$g \mid X^{33} - 1$, $\deg(g) = 30$, and $\varphi^{-1}_{\alpha, g} = X^{22} + X^{11} + 1 \in
\mathbb{F}_2[X]$, so Theorem 24 ($k = 0$) produces $C = B_2(\alpha, 3, 31)$ of dimension $23$
with $d(C) = \Delta(C) = 3$. -/
theorem example_thirty_one_n33 {L : Type*} [Field L] [Algebra (ZMod 2) L] {α : L}
    (hα : IsPrimitiveRoot α 33) (hα_min : α ^ 10 + α ^ 7 + α ^ 5 + α ^ 3 + 1 = 0) :
    let m₁ := binPoly {10, 7, 5, 3, 0}
    let m₃ := binPoly {10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0}
    let m₅ := binPoly {10, 9, 5, 1, 0}
    let g := m₁ * m₃ * m₅
    let T := bchDefiningSet 2 3 (31 : ZMod 33)
    let C := bchCode (ZMod 2) 33 α 3 31
    coprimeCosetReps 2 33 = {1, 5} ∧
    (m₁.map (algebraMap (ZMod 2) L)).eval α = 0 ∧
    (m₃.map (algebraMap (ZMod 2) L)).eval (α ^ 3) = 0 ∧
    (m₅.map (algebraMap (ZMod 2) L)).eval (α ^ 5) = 0 ∧
    g = binPoly {30, 27, 24, 21, 18, 15, 12, 9, 6, 3, 0} ∧
    g ∣ X ^ 33 - 1 ∧
    g.natDegree = 30 ∧
    idftPoly 33 α (g.map (algebraMap (ZMod 2) L)) =
      (X ^ 22 + X ^ 11 + 1 : (ZMod 2)[X]).map (algebraMap (ZMod 2) L) ∧
    idftPoly 33 α (g.map (algebraMap (ZMod 2) L)) ∈
      Set.range (Polynomial.map (algebraMap (ZMod 2) L)) ∧
    T = cyclotomicCoset 2 (1 : ZMod 33) ∧
    33 - T.card = 23 ∧
    definingSetBCHBound T = 3 ∧
    definingSetBCHBound (T.image ((5 : ZMod 33) * ·)) = 3 ∧
    Module.finrank (ZMod 2) C = 23 ∧
    (C : Set (Fin 33 → ZMod 2)).hammingMinDist = maxBCHBound L C ∧
    maxBCHBound L C = 3 := by
  dsimp only
  have hn : ((33 : ℕ) : ZMod 2) ≠ 0 := by decide
  have hnL : ((33 : ℕ) : L) ≠ 0 := by
    rw [← map_natCast (algebraMap (ZMod 2) L) 33]
    exact (map_ne_zero (algebraMap (ZMod 2) L)).mpr hn
  have hc10 : ∀ a : ZMod 33,
      cyclotomicCoset 2 a = (Finset.range 10).image fun k ↦ (2 : ZMod 33) ^ k * a :=
    cyclotomicCoset_eq_image_range (by decide) (by decide)
  have hM : ((binPoly {10, 7, 5, 3, 0}).map (algebraMap (ZMod 2) L)).eval α = 0 := by
    rw [binPoly_def, Polynomial.map_sum, poly_eval_finset_sum]
    simp only [Polynomial.map_pow, Polynomial.map_X, eval_pow, eval_X]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simpa [add_assoc] using hα_min
  let Sg : Finset ℕ := {30, 27, 24, 21, 18, 15, 12, 9, 6, 3, 0}
  have hm₃_0 : ((binPoly {10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0}).map
      (algebraMap (ZMod 2) L)).eval (α ^ 3) = 0 := by
    simpa using eval_binPoly_pow_eq_of_factor (S := {10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0})
      (Q := {20, 15, 14, 13, 12, 10, 8, 7, 6, 5, 0}) (R := Sg)
      hα.pow_eq_one hM 3 0 (by decide) (by rw [binPoly_mul_eq_binPoly_iff]; decide)
  have hm₅_0 : ((binPoly {10, 9, 5, 1, 0}).map (algebraMap (ZMod 2) L)).eval (α ^ 5) = 0 := by
    simpa using eval_binPoly_pow_eq_of_factor (S := {10, 9, 5, 1, 0})
      (Q := {15, 12, 10, 9, 8, 7, 6, 3, 0}) (R := {25, 17, 12, 5, 0})
      hα.pow_eq_one hM 5 0 (by decide) (by rw [binPoly_mul_eq_binPoly_iff]; decide)
  have hg_eq : binPoly {10, 7, 5, 3, 0} * binPoly {10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0} *
      binPoly {10, 9, 5, 1, 0} = binPoly Sg := by
    have h13 : binPoly {10, 7, 5, 3, 0} * binPoly {10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0} =
        binPoly {20, 19, 18, 15, 14, 10, 6, 5, 2, 1, 0} := by
      rw [binPoly_mul_eq_binPoly_iff]; decide
    rw [h13, binPoly_mul_eq_binPoly_iff]; decide
  have hg_dvd : binPoly Sg ∣ X ^ 33 - 1 := by
    refine ⟨binPoly {3, 0}, ?_⟩
    rw [X_pow_sub_one_eq_binPoly (by decide), eq_comm, binPoly_mul_eq_binPoly_iff]; decide
  have hg_deg : (binPoly Sg).natDegree = 30 := by
    rw [natDegree_binPoly_eq_sup (by decide)]; decide
  have hidft_g : idftPoly 33 α ((binPoly Sg).map (algebraMap (ZMod 2) L)) =
      (X ^ 22 + X ^ 11 + 1 : (ZMod 2)[X]).map (algebraMap (ZMod 2) L) := by
    have hb : binPoly {22, 11, 0} = X ^ 22 + X ^ 11 + 1 := by
      rw [binPoly_def, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton, pow_zero]
      ring
    have hdft : dftPoly 33 α ((binPoly {22, 11, 0}).map (algebraMap (ZMod 2) L)) =
        (binPoly Sg).map (algebraMap (ZMod 2) L) := by
      have hdiv_iff : ∀ j ∈ Finset.range 33, j ∈ Sg ↔ 3 ∣ j := by decide
      ext j
      rw [coeff_dftPoly, Polynomial.coeff_map, coeff_binPoly]
      by_cases hjn : j < 33
      · simp only [hjn, ↓reduceIte, hb, Polynomial.map_add, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_one, eval_add, eval_pow, eval_X, eval_one]
        have heval : (α ^ j) ^ 22 + (α ^ j) ^ 11 + 1 =
            (α ^ (11 * j)) ^ 2 + α ^ (11 * j) + 1 := by
          rw [← pow_mul, ← pow_mul]; ring_nf
        rw [heval]
        by_cases h3 : 3 ∣ j
        · have hjS : j ∈ Sg := (hdiv_iff j (Finset.mem_range.mpr hjn)).mpr h3
          obtain ⟨k, rfl⟩ := h3
          have hw1 : α ^ (11 * (3 * k)) = 1 := by
            rw [show 11 * (3 * k) = 33 * k by ring, pow_mul, hα.pow_eq_one, one_pow]
          have h111 : (1 : L) + 1 + 1 = 1 := by
            rw [show (1 : L) + 1 + 1 = algebraMap (ZMod 2) L (1 + 1 + 1) by simp,
              show (1 + 1 + 1 : ZMod 2) = 1 from by decide, map_one]
          rw [hw1, one_pow, h111]
          simp [hjS]
        · have hjS : j ∉ Sg := fun hmem ↦ h3 ((hdiv_iff j (Finset.mem_range.mpr hjn)).mp hmem)
          set w : L := α ^ (11 * j)
          have hw3 : w ^ 3 = 1 := by
            dsimp [w]; rw [← pow_mul, show 11 * j * 3 = 33 * j by ring, pow_mul,
              hα.pow_eq_one, one_pow]
          have hwne1 : w ≠ 1 := by
            intro h1
            have hdvd : 33 ∣ 11 * j := (hα.pow_eq_one_iff_dvd (11 * j)).mp h1
            exact h3 (by omega)
          have hfact : (w - 1) * (w ^ 2 + w + 1) = 0 := by
            calc (w - 1) * (w ^ 2 + w + 1) = w ^ 3 - 1 := by ring
              _ = 0 := by rw [hw3, sub_self]
          have hw0 : w ^ 2 + w + 1 = 0 :=
            (mul_eq_zero.mp hfact).resolve_left (sub_ne_zero.mpr hwne1)
          rw [hw0]
          simp [hjS]
      · have hjS : j ∉ Sg := fun hmem ↦ hjn (by
          have hlt : ∀ i ∈ Sg, i < 33 := by decide
          exact hlt j hmem)
        simp [hjn, hjS]
    rw [← hdft, idftPoly_dftPoly hnL hα, hb]
    · rw [Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod 2) L).injective]
      exact natDegree_binPoly_lt (by decide) (by decide)
  have hmem_g : idftPoly 33 α (polyModXn 33 (X ^ 0 * (binPoly Sg).map (algebraMap (ZMod 2) L))) ∈
      Set.range (Polynomial.map (algebraMap (ZMod 2) L)) := by
    have hfix : polyModXn 33 (X ^ 0 * (binPoly Sg).map (algebraMap (ZMod 2) L)) =
        (binPoly Sg).map (algebraMap (ZMod 2) L) := by
      rw [pow_zero, one_mul, polyModXn_eq_self_of_natDegree_lt]
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod 2) L).injective]
      exact natDegree_binPoly_lt (by decide) (by decide)
    rw [hfix]
    exact ⟨_, hidft_g.symm⟩
  have hthm := bchCode_hammingMinDist_eq_maxBCHBound_of_idftPoly_mem_range hn hα hα
    (natDegree_binPoly_lt (by decide) (by decide)) hg_dvd 0 hmem_g
  dsimp only at hthm
  have hδ_eq : 33 - (binPoly Sg).natDegree = 3 := by rw [hg_deg]
  have hb_eq : (((binPoly Sg).natDegree + 0 + 1 : ℕ) : ZMod 33) = (31 : ZMod 33) := by
    rw [hg_deg]; decide
  rw [hδ_eq, hb_eq, ZMod.card 2] at hthm
  have hC_dim : Module.finrank (ZMod 2) (bchCode (ZMod 2) 33 α 3 31) = 23 := by
    rw [finrank_bchCode hn hα, ZMod.card 2, bchDefiningSet_def]; simp_rw [hc10]; decide
  have hT_arith : bchDefiningSet 2 3 (31 : ZMod 33) = cyclotomicCoset 2 (1 : ZMod 33) ∧
      33 - (bchDefiningSet 2 3 (31 : ZMod 33)).card = 23 ∧
      definingSetBCHBound (bchDefiningSet 2 3 (31 : ZMod 33)) = 3 ∧
      definingSetBCHBound ((bchDefiningSet 2 3 (31 : ZMod 33)).image ((5 : ZMod 33) * ·)) = 3 := by
    simp only [bchDefiningSet_def]; simp_rw [hc10]
    exact ⟨by decide, by decide,
      definingSetBCHBound_eq_of_run (by decide) 0 31 (by decide),
      definingSetBCHBound_eq_of_run (by decide) 0 13 (by decide)⟩
  have hmem_g' : idftPoly 33 α ((binPoly Sg).map (algebraMap (ZMod 2) L)) ∈
      Set.range (Polynomial.map (algebraMap (ZMod 2) L)) := ⟨_, hidft_g.symm⟩
  rw [hg_eq]
  refine ⟨by decide, hM, hm₃_0, hm₅_0, rfl, hg_dvd, hg_deg, hidft_g, hmem_g',
    hT_arith.1, hT_arith.2.1, hT_arith.2.2.1, hT_arith.2.2.2,
    hC_dim, hthm.2.1, hthm.2.2.1⟩

end ConcreteBCHExamples

end Papers.arxiv_2402_03965
