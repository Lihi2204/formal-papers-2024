module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Pernice, Oscar Sprumont, Mary
   Wootters, "List-Decoding Capacity Implies Capacity on the q-ary Symmetric Channel",
   arXiv:2410.20020 (v1), https://arxiv.org/abs/2410.20020. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20020.Decoding

/-!
# Sharp Transition of the Maximum-Likelihood Decoding Success Probability

This module formalizes the second half of Section 4 of Francisco Pernice, Oscar Sprumont, and
Mary Wootters, *List-Decoding Capacity Implies Capacity on the q-ary Symmetric Channel*
(`arXiv:2410.20020v1`), establishing the sharp threshold transition for the decoding success
probability $g(p) = \Pr_{z \sim p}[z \in \Omega]$ of the canonical maximum-likelihood decoder
$D^*$ of a linear code $C \subseteq \mathbb{F}_q^n$:
* the minimum positive boundary sensitivity lower bound
  $\Delta_\Omega \ge d_{\min}(C) / q - 3$;
* the differential inequality
  $g'(p) \le -\frac{1 - p}{4} \frac{\sqrt{d_{\min}(C)}}{q^{3/2}} g(p)(1 - g(p))$
  when $d_{\min}(C) \ge 4 q$ and $p \in [0, 1]$;
* the sharp transition exponential bound
  $g(p_1)(1 - g(p_0)) \le \exp\!\left(-\frac{1 - p_1}{4}
    \frac{\sqrt{d_{\min}(C)}}{q^{3/2}} (p_1 - p_0)\right)$
  for $0 \le p_0 \le p_1 \le 1$.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_20020.boundaryCount_zeroDecodingRegion_ge`: pointwise lower bound
  $h_\Omega(z) \ge d_{\min}(C) / q - 3$ whenever $h_\Omega(z) \neq 0$.
* `Papers.arxiv_2410_20020.exists_boundaryCount_zeroDecodingRegion_ne_zero`: existence of a
  word $z \in \mathbb{F}_q^n$ with $h_\Omega(z) \neq 0$ for every non-trivial linear code
  $C \neq \bot$.
* `Papers.arxiv_2410_20020.minPosBoundary_zeroDecodingRegion_ge`: minimum positive boundary
  sensitivity lower bound $\Delta_\Omega \ge d_{\min}(C) / q - 3$.
* `Papers.arxiv_2410_20020.deriv_decodingSuccessProb_le`: upper bound on $\frac{d}{dp} g(p)$
  for linear codes with $d_{\min}(C) \ge 4 q$.
* `Papers.arxiv_2410_20020.decodingSuccessProb_sharp_transition`: exponential sharp transition
  bound on $g(p_1)(1 - g(p_0))$ for $0 \le p_0 \le p_1 \le 1$.

## Source correspondence

* Section 4, Lemma 12 (`\label{bounddelta}`, `main.tex:500-556`) $\leftrightarrow$
  `boundaryCount_zeroDecodingRegion_ge`, `exists_boundaryCount_zeroDecodingRegion_ne_zero`,
  `minPosBoundary_zeroDecodingRegion_ge`.
* Section 4, Lemma 13 (`\label{boundderivative}`, `main.tex:559-577`) $\leftrightarrow$
  `deriv_decodingSuccessProb_le`.
* Section 4, Theorem 14 (`\label{gbound}`, `main.tex:583-611`) $\leftrightarrow$
  `decodingSuccessProb_sharp_transition`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_20020

open Finset Real
open scoped BigOperators

variable {F : Type*}

/-! ### Section 4: Minimum Distance to the Code and Coordinate Update Helpers -/

/-- For any linear code $C \subseteq F^n$ and word $z \in F^n$, the minimum Hamming distance
$d(z, C)$ equals $d(z, D^*(z))$. -/
theorem minDistToCode_eq_hammingDist_mlDecoder {n : ℕ} [Ring F] [Fintype F] [DecidableEq F]
    (C : Submodule F (Fin n → F)) (z : Fin n → F) :
    minDistToCode (C : Set (Fin n → F)) z = hammingDist z (mlDecoder C z) := by
  refine le_antisymm (minDistToCode_le_hammingDist z (mlDecoder_mem C z)) ?_
  refine le_csInf ⟨hammingDist z 0, 0, C.zero_mem, rfl⟩ ?_
  rintro d ⟨c', hc', rfl⟩
  exact hammingDist_mlDecoder_le C z hc'

/-- For $z \in \Omega = \Omega_0$, the minimum distance from $z$ to $C$ is $d(z, 0)$. -/
theorem minDistToCode_eq_hammingDist_zero_of_mem_zeroDecodingRegion {n : ℕ} [Ring F] [Fintype F]
    [DecidableEq F] {C : Submodule F (Fin n → F)} {z : Fin n → F}
    (hz : z ∈ zeroDecodingRegion C) :
    minDistToCode (C : Set (Fin n → F)) z = hammingDist z 0 := by
  rw [minDistToCode_eq_hammingDist_mlDecoder, mem_zeroDecodingRegion_iff.mp hz]

private theorem wordSupport_update_of_ne_zero {n : ℕ} [Zero F] [DecidableEq F]
    (z : Fin n → F) (j : Fin n) {b : F} (hb : b ≠ 0) :
    wordSupport (Function.update z j b) = insert j (wordSupport z) := by
  ext k
  by_cases hkj : k = j
  · subst hkj
    simp [hb]
  · simp [hkj]

private theorem hammingDist_update_zero_right_of_eq_zero {n : ℕ} [Zero F] [DecidableEq F]
    {z : Fin n → F} {j : Fin n} (hzj : z j = 0) {b : F} (hb : b ≠ 0) :
    hammingDist (Function.update z j b) 0 = hammingDist z 0 + 1 := by
  simp only [hammingDist_zero_right, ← card_wordSupport_eq_hammingNorm]
  have hj_not_mem : j ∉ wordSupport z := by simp [hzj]
  rw [wordSupport_update_of_ne_zero z j hb, Finset.card_insert_of_notMem hj_not_mem]

private theorem wordSupport_update_sub_self_eq_erase {n : ℕ} [AddGroup F] [DecidableEq F]
    (z c : Fin n → F) (j : Fin n) :
    wordSupport (Function.update z j (c j) - c) = (wordSupport (z - c)).erase j := by
  ext k
  by_cases hkj : k = j
  · subst hkj
    simp
  · simp [hkj]

private theorem hammingDist_update_self_add_one {n : ℕ} [AddGroup F] [DecidableEq F]
    {z c : Fin n → F} {j : Fin n} (hjc : z j ≠ c j) :
    hammingDist (Function.update z j (c j)) c + 1 = hammingDist z c := by
  simp only [← card_wordSupport_sub_eq_hammingDist]
  have hj_mem : j ∈ wordSupport (z - c) := by
    rw [mem_wordSupport_iff, Pi.sub_apply, sub_ne_zero]
    exact hjc
  rw [wordSupport_update_sub_self_eq_erase, Finset.card_erase_add_one hj_mem]

private theorem hammingDist_le_hammingDist_update_of_ne {n : ℕ} [AddGroup F] [DecidableEq F]
    (z c : Fin n → F) (j : Fin n) {b : F} (hbc : b ≠ c j) :
    hammingDist z c ≤ hammingDist (Function.update z j b) c := by
  simp only [← card_wordSupport_sub_eq_hammingDist]
  refine Finset.card_le_card fun k hk ↦ ?_
  rw [mem_wordSupport_iff, Pi.sub_apply, sub_ne_zero] at hk ⊢
  by_cases hkj : k = j
  · subst hkj
    simpa using hbc
  · simpa [Function.update_of_ne hkj] using hk

private theorem hammingDist_le_hammingDist_update_add_one {n : ℕ} [AddGroup F] [DecidableEq F]
    (z c : Fin n → F) (j : Fin n) (b : F) :
    hammingDist z c ≤ hammingDist (Function.update z j b) c + 1 := by
  by_cases hbc : b = c j
  · subst hbc
    by_cases hjc : z j = c j
    · have h_upd : Function.update z j (c j) = z := by
        rw [← hjc, Function.update_eq_self]
      rw [h_upd]
      omega
    · have h_eq := hammingDist_update_self_add_one hjc
      omega
  · exact (hammingDist_le_hammingDist_update_of_ne z c j hbc).trans (Nat.le_add_right _ 1)

private theorem wordSupport_sub_sdiff_eq {n : ℕ} [AddGroup F] [DecidableEq F]
    (z c : Fin n → F) :
    wordSupport (z - c) \ wordSupport z = wordSupport c \ wordSupport z := by
  ext k
  simp only [Finset.mem_sdiff, mem_wordSupport_iff, Pi.sub_apply, not_not]
  constructor
  · rintro ⟨hsub, hzk⟩
    rw [hzk, zero_sub, neg_ne_zero] at hsub
    exact ⟨hsub, hzk⟩
  · rintro ⟨hck, hzk⟩
    refine ⟨?_, hzk⟩
    rw [hzk, zero_sub, neg_ne_zero]
    exact hck

/-! ### Section 4: Lemma 12 (Minimum Positive Boundary Sensitivity Lower Bound) -/

/-- Pointwise lower bound on the boundary sensitivity of the zero-codeword decoding region
$\Omega$: for any linear code $C \subseteq \mathbb{F}_q^n$ and any word $z \in \mathbb{F}_q^n$
with $h_\Omega(z) \neq 0$, $h_\Omega(z) \ge d_{\min}(C) / q - 3$. -/
theorem boundaryCount_zeroDecodingRegion_ge {n : ℕ} [Field F] [Fintype F] [DecidableEq F]
    (C : Submodule F (Fin n → F)) {z : Fin n → F}
    (hz : boundaryCount (charFun (zeroDecodingRegion C)) z ≠ 0) :
    ((C : Set (Fin n → F)).hammingMinDist : ℝ) / (Fintype.card F : ℝ) - 3 ≤
      (boundaryCount (charFun (zeroDecodingRegion C)) z : ℝ) := by
  let f : (Fin n → F) → ℝ := charFun (zeroDecodingRegion C)
  have hfz1 : f z = 1 := by
    by_contra hne
    exact hz (boundaryCount_of_ne_one hne)
  have hz_mem : z ∈ zeroDecodingRegion C := by
    by_contra hnot
    have : f z = 0 := by simp [f, hnot]
    linarith
  have hz_dec : mlDecoder C z = 0 := mem_zeroDecodingRegion_iff.mp hz_mem
  let B : Finset (Fin n) :=
    @Finset.filter (Fin n)
      (fun i : Fin n ↦ z i = 0 ∧ ∃ a : F, a ≠ 0 ∧ f (Function.update z i a) = 0)
      (Classical.decPred _) Finset.univ
  have hB_card : boundaryCount f z = B.card := boundaryCount_of_eq_one hfz1
  have hB_nonempty : B.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero (hB_card ▸ hz))
  obtain ⟨i, hiB⟩ := hB_nonempty
  have hi_prop : z i = 0 ∧ ∃ a : F, a ≠ 0 ∧ f (Function.update z i a) = 0 := by
    simpa [B, @Finset.mem_filter _ _ (Classical.decPred _)] using hiB
  rcases hi_prop with ⟨hzi0, a, ha0, hfa0⟩
  let za : Fin n → F := Function.update z i a
  have hza_not_mem : za ∉ zeroDecodingRegion C := by
    intro hmem
    have : f za = 1 := by simp [f, hmem]
    linarith
  let c : Fin n → F := mlDecoder C za
  have hc_mem : c ∈ C := mlDecoder_mem C za
  have hc0 : c ≠ 0 := by
    intro h0
    exact hza_not_mem (mem_zeroDecodingRegion_iff.mpr h0)
  have h_za_le : wordLe (za - c) za := by
    simpa using wordLe_sub_mlDecoder C za C.zero_mem
  have h_za_ne : za - c ≠ za := by
    intro h
    exact hc0 (sub_eq_self.mp h)
  have h_za_lt : wordLt (za - c) za := wordLt_iff_le_and_ne.mpr ⟨h_za_le, h_za_ne⟩
  have h_dist_za_le : hammingDist za c ≤ hammingDist za 0 := by
    simpa [← card_wordSupport_sub_eq_hammingDist, hammingDist_zero_right] using
      hammingNorm_le_of_wordLe h_za_le
  have h_dist_za0 : hammingDist za 0 = hammingDist z 0 + 1 :=
    hammingDist_update_zero_right_of_eq_zero hzi0 ha0
  have h_dist_zc_le_za : hammingDist z c ≤ hammingDist za c + 1 :=
    hammingDist_le_hammingDist_update_add_one z c i a
  have h_dist_z0_le_zc : hammingDist z 0 ≤ hammingDist z c := by
    have := hammingDist_mlDecoder_le C z hc_mem
    rwa [hz_dec] at this
  have h_dist_zc_le : hammingDist z c ≤ hammingDist z 0 + 2 := by omega
  have h_minDist_z : minDistToCode (C : Set (Fin n → F)) z = hammingDist z 0 :=
    minDistToCode_eq_hammingDist_zero_of_mem_zeroDecodingRegion hz_mem
  let S : Finset (Fin n) := wordSupport c \ wordSupport z
  have h_large := large_support C hc_mem hc0 h_dist_z0_le_zc
  rw [h_minDist_z] at h_large
  have h_S_ge :
      ((C : Set (Fin n → F)).hammingMinDist : ℝ) / (Fintype.card F : ℝ) - 2 ≤ (S.card : ℝ) := by
    have h_diff_le : (hammingDist z c : ℝ) ≤ (hammingDist z 0 : ℝ) + 2 := by
      exact_mod_cast h_dist_zc_le
    linarith
  by_cases h_case1 : hammingDist z c ≤ hammingDist z 0 + 1
  · have h_sub : S ⊆ B := by
      intro j hjS
      have hj_supp : c j ≠ 0 ∧ z j = 0 := by
        simpa [S, Finset.mem_sdiff, mem_wordSupport_iff] using hjS
      rcases hj_supp with ⟨hcj, hzj⟩
      rw [@Finset.mem_filter _ _ (Classical.decPred _)]
      refine ⟨Finset.mem_univ j, hzj, c j, hcj, ?_⟩
      let zj : Fin n → F := Function.update z j (c j)
      have h_zj0 : hammingDist zj 0 = hammingDist z 0 + 1 :=
        hammingDist_update_zero_right_of_eq_zero hzj hcj
      have h_zjc : hammingDist zj c + 1 = hammingDist z c :=
        hammingDist_update_self_add_one (by rw [hzj]; exact hcj.symm)
      have h_norm_lt : hammingNorm (zj - c) < hammingNorm zj := by
        rw [← card_wordSupport_eq_hammingNorm, card_wordSupport_sub_eq_hammingDist,
          ← hammingDist_zero_right]
        omega
      have h_lt : wordLt (zj - c) zj := wordLt_of_hammingNorm_lt h_norm_lt
      have h_not_mem : zj ∉ zeroDecodingRegion C := by
        rw [mem_zeroDecodingRegion_iff, mlDecoder_eq_zero_iff]
        intro h_all
        exact (not_wordLe_iff_wordLt.mpr h_lt) (h_all c hc_mem)
      simp [f, zj, h_not_mem]
    have h_card_le : (S.card : ℝ) ≤ (boundaryCount f z : ℝ) := by
      rw [hB_card]
      exact_mod_cast Finset.card_le_card h_sub
    linarith
  · have h_case2 : hammingDist z c = hammingDist z 0 + 2 := by omega
    have ha_eq_ci : a = c i := by
      by_contra hne
      have h_le := hammingDist_le_hammingDist_update_of_ne z c i hne
      change hammingDist z c ≤ hammingDist za c at h_le
      omega
    have hci_ne : c i ≠ 0 := ha_eq_ci ▸ ha0
    have hiS : i ∈ S := by
      simp [S, hci_ne, hzi0]
    have h_za_eq : za = Function.update z i (c i) := by
      simp [za, ha_eq_ci]
    have h_dist_zac_add : hammingDist za c + 1 = hammingDist z c := by
      rw [h_za_eq]
      exact hammingDist_update_self_add_one (by rw [hzi0]; exact hci_ne.symm)
    have h_norm_za_eq : hammingNorm (za - c) = hammingNorm za := by
      rw [← card_wordSupport_eq_hammingNorm, card_wordSupport_sub_eq_hammingDist,
        ← hammingDist_zero_right]
      omega
    have hi_in_za : i ∈ wordSupport za := by
      simp [za, ha0]
    have hi_not_in_zac : i ∉ wordSupport (za - c) := by
      simp [h_za_eq]
    have h_supp_za_ne : wordSupport (za - c) ≠ wordSupport za := by
      intro h_eq
      exact hi_not_in_zac (h_eq ▸ hi_in_za)
    let j_star : Fin n := S.min' ⟨i, hiS⟩
    have hj_star_mem : j_star ∈ S := Finset.min'_mem S ⟨i, hiS⟩
    have hj_star_le : ∀ j ∈ S, j_star ≤ j := fun j hj ↦ Finset.min'_le S j hj
    have hj_star_le_i : j_star ≤ i := hj_star_le i hiS
    have h_min_agree : ∀ k < j_star, ((z - c) k = 0 ↔ z k = 0) := by
      intro k hk
      have hk_not_S : k ∉ S := by
        intro hkS
        exact not_le_of_gt hk (hj_star_le k hkS)
      have hk_ne_i : k ≠ i := ne_of_lt (lt_of_lt_of_le hk hj_star_le_i)
      constructor
      · intro h_sub0
        by_contra hzk_ne
        have hk_in_za : k ∈ wordSupport za \ wordSupport (za - c) := by
          rw [Finset.mem_sdiff, mem_wordSupport_iff, mem_wordSupport_iff, not_not]
          have h_sub0' : z k - c k = 0 := h_sub0
          simp [za, hk_ne_i, hzk_ne, h_sub0']
        obtain ⟨j, hj_mem, hjk⟩ :=
          exists_lt_in_sdiff_of_wordLt_of_hammingNorm_eq h_norm_za_eq h_za_lt h_supp_za_ne
            k hk_in_za
        have hj_ne_i : j ≠ i := by
          rintro rfl
          exact (Finset.mem_sdiff.mp hj_mem).2 hi_in_za
        have hj_in_S : j ∈ S := by
          change j ∈ wordSupport c \ wordSupport z
          rw [← wordSupport_sub_sdiff_eq]
          rw [Finset.mem_sdiff, mem_wordSupport_iff, mem_wordSupport_iff] at hj_mem ⊢
          simpa [za, Function.update_of_ne hj_ne_i] using hj_mem
        exact not_le_of_gt (lt_trans hjk hk) (hj_star_le j hj_in_S)
      · intro hzk0
        by_contra h_sub_ne
        have hk_in_S : k ∈ S := by
          change k ∈ wordSupport c \ wordSupport z
          rw [← wordSupport_sub_sdiff_eq, Finset.mem_sdiff, mem_wordSupport_iff,
            mem_wordSupport_iff, not_not]
          exact ⟨h_sub_ne, hzk0⟩
        exact hk_not_S hk_in_S
    have h_erase_sub : S.erase j_star ⊆ B := by
      intro j hj_erase
      have hj_ne_star : j ≠ j_star := (Finset.mem_erase.mp hj_erase).1
      have hjS : j ∈ S := (Finset.mem_erase.mp hj_erase).2
      have hj_star_lt_j : j_star < j := lt_of_le_of_ne (hj_star_le j hjS) hj_ne_star.symm
      have hj_supp : c j ≠ 0 ∧ z j = 0 := by
        simpa [S, Finset.mem_sdiff, mem_wordSupport_iff] using hjS
      rcases hj_supp with ⟨hcj, hzj⟩
      rw [@Finset.mem_filter _ _ (Classical.decPred _)]
      refine ⟨Finset.mem_univ j, hzj, c j, hcj, ?_⟩
      let zj : Fin n → F := Function.update z j (c j)
      have h_zj0 : hammingDist zj 0 = hammingDist z 0 + 1 :=
        hammingDist_update_zero_right_of_eq_zero hzj hcj
      have h_zjc : hammingDist zj c + 1 = hammingDist z c :=
        hammingDist_update_self_add_one (by rw [hzj]; exact hcj.symm)
      have h_norm_eq : hammingNorm (zj - c) = hammingNorm zj := by
        rw [← card_wordSupport_eq_hammingNorm, card_wordSupport_sub_eq_hammingDist,
          ← hammingDist_zero_right]
        omega
      have hj_star_supp : c j_star ≠ 0 ∧ z j_star = 0 := by
        simpa [S, Finset.mem_sdiff, mem_wordSupport_iff] using hj_star_mem
      have h_zjc_star : (zj - c) j_star ≠ 0 := by
        simp [zj, Function.update_of_ne hj_ne_star.symm, hj_star_supp.2, hj_star_supp.1]
      have h_zj_star : zj j_star = 0 := by
        simp [zj, Function.update_of_ne hj_ne_star.symm, hj_star_supp.2]
      have h_min_zj : ∀ k < j_star, ((zj - c) k = 0 ↔ zj k = 0) := by
        intro k hk
        have hkj : k ≠ j := ne_of_lt (lt_trans hk hj_star_lt_j)
        simpa [zj, Function.update_of_ne hkj] using h_min_agree k hk
      have h_lt : wordLt (zj - c) zj :=
        wordLt_of_hammingNorm_eq_of_min_diff h_norm_eq j_star h_zjc_star h_zj_star h_min_zj
      have h_not_mem : zj ∉ zeroDecodingRegion C := by
        rw [mem_zeroDecodingRegion_iff, mlDecoder_eq_zero_iff]
        intro h_all
        exact (not_wordLe_iff_wordLt.mpr h_lt) (h_all c hc_mem)
      simp [f, zj, h_not_mem]
    have h_card_erase : (S.erase j_star).card + 1 = S.card :=
      Finset.card_erase_add_one hj_star_mem
    have h_erase_le : (S.erase j_star).card ≤ boundaryCount f z := by
      rw [hB_card]
      exact Finset.card_le_card h_erase_sub
    have h_real_le : (S.card : ℝ) - 1 ≤ (boundaryCount f z : ℝ) := by
      have : ((S.erase j_star).card : ℝ) ≤ (boundaryCount f z : ℝ) := by
        exact_mod_cast h_erase_le
      have h_cast : ((S.erase j_star).card : ℝ) + 1 = (S.card : ℝ) := by
        exact_mod_cast h_card_erase
      linarith
    linarith

/-- For every non-trivial linear code $C \neq \bot$ in $F^n$, there exists a word $z \in F^n$
at which the boundary sensitivity $h_\Omega(z)$ is non-zero. -/
theorem exists_boundaryCount_zeroDecodingRegion_ne_zero {n : ℕ} [Ring F] [Fintype F]
    [DecidableEq F] {C : Submodule F (Fin n → F)} (hC : C ≠ ⊥) :
    ∃ z : Fin n → F, boundaryCount (charFun (zeroDecodingRegion C)) z ≠ 0 := by
  classical
  obtain ⟨c, hcC, hc0⟩ := (Submodule.ne_bot_iff C).mp hC
  let W : Finset (Fin n → F) :=
    @Finset.filter (Fin n → F)
      (fun w : Fin n → F ↦ w ∈ zeroDecodingRegion C ∧ ∀ k : Fin n, w k = 0 ∨ w k = c k)
      (Classical.decPred _) Finset.univ
  have h0W : (0 : Fin n → F) ∈ W := by
    rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    exact ⟨Finset.mem_univ 0, zero_mem_zeroDecodingRegion C, fun _ ↦ Or.inl rfl⟩
  obtain ⟨z, hzW, hz_min⟩ := Finset.exists_min_image W (fun w ↦ hammingDist w c) ⟨0, h0W⟩
  have hz_prop : z ∈ zeroDecodingRegion C ∧ ∀ k : Fin n, z k = 0 ∨ z k = c k := by
    simpa [W, @Finset.mem_filter _ _ (Classical.decPred _)] using hzW
  rcases hz_prop with ⟨hz_mem, hz_coords⟩
  have hc_not_mem : c ∉ zeroDecodingRegion C := by
    rw [mem_zeroDecodingRegion_iff, mlDecoder_codeword C hcC]
    exact hc0
  have hzc_ne : z ≠ c := by
    rintro rfl
    exact hc_not_mem hz_mem
  obtain ⟨i, hzi_ne_ci⟩ := Function.ne_iff.mp hzc_ne
  have hzi0 : z i = 0 := (hz_coords i).resolve_right hzi_ne_ci
  have hci0 : c i ≠ 0 := by
    rw [← hzi0]
    exact hzi_ne_ci.symm
  let z' : Fin n → F := Function.update z i (c i)
  have hz'_dist : hammingDist z' c + 1 = hammingDist z c :=
    hammingDist_update_self_add_one hzi_ne_ci
  have hz'_coords : ∀ k : Fin n, z' k = 0 ∨ z' k = c k := by
    intro k
    by_cases hki : k = i
    · subst hki
      exact Or.inr (Function.update_self k (c k) z)
    · simpa [z', Function.update_of_ne hki] using hz_coords k
  have hz'_not_mem : z' ∉ zeroDecodingRegion C := by
    intro hz'_mem
    have hz'W : z' ∈ W := by
      rw [@Finset.mem_filter _ _ (Classical.decPred _)]
      exact ⟨Finset.mem_univ z', hz'_mem, hz'_coords⟩
    have h_le := hz_min z' hz'W
    omega
  refine ⟨z, ?_⟩
  have hfz1 : charFun (zeroDecodingRegion C) z = 1 := by simp [hz_mem]
  rw [boundaryCount_of_eq_one hfz1]
  refine ne_of_gt (Finset.card_pos.mpr ⟨i, ?_⟩)
  rw [@Finset.mem_filter _ _ (Classical.decPred _)]
  refine ⟨Finset.mem_univ i, hzi0, c i, hci0, ?_⟩
  simp [z', hz'_not_mem]

/-- For any linear code $C \subseteq \mathbb{F}_q^n$, the minimum positive boundary
sensitivity $\Delta_\Omega$ of the zero-codeword decoding region $\Omega$ satisfies
$\Delta_\Omega \ge d_{\min}(C) / q - 3$. -/
theorem minPosBoundary_zeroDecodingRegion_ge {n : ℕ} [Field F] [Fintype F] [DecidableEq F]
    (C : Submodule F (Fin n → F)) :
    ((C : Set (Fin n → F)).hammingMinDist : ℝ) / (Fintype.card F : ℝ) - 3 ≤
      (minPosBoundary (charFun (zeroDecodingRegion C)) : ℝ) := by
  by_cases hC : C = ⊥
  · subst hC
    have h_sub : ((⊥ : Submodule F (Fin n → F)) : Set (Fin n → F)).Subsingleton := by
      intro x hx y hy
      simp only [SetLike.mem_coe, Submodule.mem_bot] at hx hy
      rw [hx, hy]
    rw [Set.hammingMinDist_eq_zero_of_subsingleton h_sub, Nat.cast_zero, zero_div, zero_sub]
    have h_nonneg :
        (0 : ℝ) ≤
          (minPosBoundary (charFun (zeroDecodingRegion (⊥ : Submodule F (Fin n → F)))) : ℝ) :=
      Nat.cast_nonneg _
    linarith
  · obtain ⟨z₀, hz₀⟩ := exists_boundaryCount_zeroDecodingRegion_ne_zero hC
    let S : Set ℕ :=
      {k : ℕ | ∃ z : Fin n → F,
        boundaryCount (charFun (zeroDecodingRegion C)) z = k ∧ k ≠ 0}
    have hS_nonempty : S.Nonempty := ⟨_, z₀, rfl, hz₀⟩
    obtain ⟨z, hz_eq, hz_ne⟩ := Nat.sInf_mem hS_nonempty
    have h_min_eq :
        minPosBoundary (charFun (zeroDecodingRegion C)) =
          boundaryCount (charFun (zeroDecodingRegion C)) z :=
      hz_eq.symm
    rw [h_min_eq]
    exact boundaryCount_zeroDecodingRegion_ge C (hz_eq.symm ▸ hz_ne)

/-! ### Section 4: Lemma 13 (Derivative Upper Bound for $g(p)$) -/

/-- Exact `HasDerivAt` for the decoding success probability $g(p) = \Pr_{z \sim p}[z \in \Omega]$
at any $p \in \mathbb{R}$. -/
theorem hasDerivAt_decodingSuccessProb {n : ℕ} [Ring F] [Fintype F] [DecidableEq F]
    [Nontrivial F] (C : Submodule F (Fin n → F)) (p : ℝ) :
    HasDerivAt (decodingSuccessProb C)
      (-(1 / ((Fintype.card F : ℝ) - 1)) *
        qaryExpect p (fun z ↦
          ∑ i : Fin n, ∑ a ∈ Finset.univ.erase (0 : F),
            (charFun (zeroDecodingRegion C) (Function.update z i 0) -
              charFun (zeroDecodingRegion C) (Function.update z i a)))) p := by
  have h_eq : decodingSuccessProb C = fun t ↦ qaryExpect t (charFun (zeroDecodingRegion C)) := by
    ext t
    rw [decodingSuccessProb_def, qaryExpect_charFun_eq_qaryProb]
  rw [h_eq]
  exact hasDerivAt_qaryExpect (charFun (zeroDecodingRegion C)) p

theorem decodingSuccessProb_nonneg {n : ℕ} [Ring F] [Fintype F] [DecidableEq F] [Nontrivial F]
    (C : Submodule F (Fin n → F)) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    0 ≤ decodingSuccessProb C p :=
  qaryProb_nonneg hp (zeroDecodingRegion C)

theorem decodingSuccessProb_le_one {n : ℕ} [Ring F] [Fintype F] [DecidableEq F] [Nontrivial F]
    (C : Submodule F (Fin n → F)) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    decodingSuccessProb C p ≤ 1 :=
  qaryProb_le_one hp (zeroDecodingRegion C)

theorem antitoneOn_decodingSuccessProb {n : ℕ} [Ring F] [Fintype F] [DecidableEq F]
    [Nontrivial F] (C : Submodule F (Fin n → F)) :
    AntitoneOn (decodingSuccessProb C) (Set.Icc 0 1) := by
  have h_eq : decodingSuccessProb C = fun t ↦ qaryExpect t (charFun (zeroDecodingRegion C)) := by
    ext t
    rw [decodingSuccessProb_def, qaryExpect_charFun_eq_qaryProb]
  rw [h_eq]
  exact antitoneOn_qaryExpect_of_isMonotoneDecreasing
    (isMonotoneDecreasing_charFun_zeroDecodingRegion C)

/-- For any linear code $C \subseteq \mathbb{F}_q^n$ with minimum distance
$d_{\min}(C) \ge 4 q$ and noise parameter $p \in [0, 1]$,
$\frac{d}{dp} \Pr_{z \sim p}[z \in \Omega] \le
  -\frac{1 - p}{4} \frac{\sqrt{d_{\min}(C)}}{q^{3/2}}
  \Pr_{z \sim p}[z \in \Omega]\bigl(1 - \Pr_{z \sim p}[z \in \Omega]\bigr)$. -/
theorem deriv_decodingSuccessProb_le {n : ℕ} [Field F] [Fintype F] [DecidableEq F]
    (C : Submodule F (Fin n → F))
    (hd : 4 * Fintype.card F ≤ (C : Set (Fin n → F)).hammingMinDist)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    deriv (decodingSuccessProb C) p ≤
      -(1 - p) / 4 *
        (√((C : Set (Fin n → F)).hammingMinDist : ℝ) /
          (Fintype.card F : ℝ) ^ (3 / 2 : ℝ)) *
        (decodingSuccessProb C p * (1 - decodingSuccessProb C p)) := by
  let f : (Fin n → F) → ℝ := charFun (zeroDecodingRegion C)
  let q : ℝ := (Fintype.card F : ℝ)
  let d : ℝ := ((C : Set (Fin n → F)).hammingMinDist : ℝ)
  let Δ : ℝ := (minPosBoundary f : ℝ)
  let g : ℝ := decodingSuccessProb C p
  have hf_mono : IsMonotoneDecreasing f := isMonotoneDecreasing_charFun_zeroDecodingRegion C
  have h_fn_eq : decodingSuccessProb C = fun t ↦ qaryExpect t f := by
    ext t
    rw [decodingSuccessProb_def, qaryExpect_charFun_eq_qaryProb]
  have h_g_eq : qaryExpect p f = g := by
    dsimp [g, f]
    rw [decodingSuccessProb_def, qaryExpect_charFun_eq_qaryProb]
  have hq_gt_one : 1 < q := by
    dsimp [q]
    exact_mod_cast Fintype.one_lt_card (α := F)
  have hq_pos : 0 < q := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  have h_russo := russo_qary hf_mono hp
  rw [← h_fn_eq] at h_russo
  have h_iso := expectation_boundaryCount_ge hf_mono hp
  rw [h_g_eq] at h_iso
  have h_neg_inv : -(1 / (q - 1)) ≤ 0 := by
    have : 0 ≤ 1 / (q - 1) := div_nonneg zero_le_one hq1_pos.le
    linarith
  have h_step1 :
      deriv (decodingSuccessProb C) p ≤
        -(1 / (q - 1)) * ((1 - p) / 2 * √Δ * (g * (1 - g))) :=
    h_russo.trans (mul_le_mul_of_nonpos_left h_iso h_neg_inv)
  have hd_real : 4 * q ≤ d := by
    dsimp [q, d]
    exact_mod_cast hd
  have h_dq_ge_four : 4 ≤ d / q := (le_div_iff₀ hq_pos).mpr hd_real
  have h_delta_ge : d / (4 * q) ≤ Δ := by
    have h_bound := minPosBoundary_zeroDecodingRegion_ge C
    change d / q - 3 ≤ Δ at h_bound
    have h_alg : d / (4 * q) ≤ d / q - 3 := by
      have : d / (4 * q) = (d / q) / 4 := by ring
      linarith
    exact h_alg.trans h_bound
  have h_sqrt_delta : √d / (2 * √q) ≤ √Δ := by
    have h_sqrt_le := Real.sqrt_le_sqrt h_delta_ge
    have h_sqrt4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h_lhs : √(d / (4 * q)) = √d / (2 * √q) := by
      rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        h_sqrt4]
    rwa [h_lhs] at h_sqrt_le
  have h_q_le : 1 / q ≤ 1 / (q - 1) :=
    one_div_le_one_div_of_le hq1_pos (by linarith)
  have h_q_rpow : q ^ (3 / 2 : ℝ) = q * √q := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hq_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have h_coeff_le :
      (1 / 4) * (√d / q ^ (3 / 2 : ℝ)) ≤ (1 / (q - 1)) * (1 / 2 * √Δ) := by
    rw [h_q_rpow]
    have h_id : (1 / 4) * (√d / (q * √q)) = (1 / q) * (1 / 2 * (√d / (2 * √q))) := by ring
    rw [h_id]
    refine mul_le_mul h_q_le
      (mul_le_mul_of_nonneg_left h_sqrt_delta (by norm_num))
      (by positivity) (by positivity)
  have hg_nonneg : 0 ≤ g := decodingSuccessProb_nonneg C hp
  have hg_le_one : g ≤ 1 := decodingSuccessProb_le_one C hp
  have h_factor_nonneg : 0 ≤ (1 - p) * (g * (1 - g)) :=
    mul_nonneg (sub_nonneg.mpr hp.2) (mul_nonneg hg_nonneg (sub_nonneg.mpr hg_le_one))
  have h_prod_le := mul_le_mul_of_nonneg_right h_coeff_le h_factor_nonneg
  refine h_step1.trans ?_
  change -(1 / (q - 1)) * ((1 - p) / 2 * √Δ * (g * (1 - g))) ≤
    -(1 - p) / 4 * (√d / q ^ (3 / 2 : ℝ)) * (g * (1 - g))
  linarith

/-! ### Section 4: Theorem 14 (Sharp Transition of $g(p)$) -/

/-- For any linear code $C \subseteq \mathbb{F}_q^n$ with minimum distance
$d_{\min}(C) \ge 4 q$ and noise parameters $0 \le p_0 \le p_1 \le 1$,
$g(p_1)\bigl(1 - g(p_0)\bigr) \le
  \exp\!\left(-\frac{1 - p_1}{4} \frac{\sqrt{d_{\min}(C)}}{q^{3/2}} (p_1 - p_0)\right)$. -/
theorem decodingSuccessProb_sharp_transition {n : ℕ} [Field F] [Fintype F] [DecidableEq F]
    (C : Submodule F (Fin n → F))
    (hd : 4 * Fintype.card F ≤ (C : Set (Fin n → F)).hammingMinDist)
    {p₀ p₁ : ℝ} (hp₀ : 0 ≤ p₀) (hp₀₁ : p₀ ≤ p₁) (hp₁ : p₁ ≤ 1) :
    decodingSuccessProb C p₁ * (1 - decodingSuccessProb C p₀) ≤
      Real.exp (-(1 - p₁) / 4 *
        (√((C : Set (Fin n → F)).hammingMinDist : ℝ) /
          (Fintype.card F : ℝ) ^ (3 / 2 : ℝ)) *
        (p₁ - p₀)) := by
  let g : ℝ → ℝ := decodingSuccessProb C
  let α : ℝ :=
    √((C : Set (Fin n → F)).hammingMinDist : ℝ) / (Fintype.card F : ℝ) ^ (3 / 2 : ℝ)
  let K : ℝ := (1 - p₁) / 4 * α
  have hp₀_icc : p₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hp₀, hp₀₁.trans hp₁⟩
  have hp₁_icc : p₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hp₀.trans hp₀₁, hp₁⟩
  have hg₀_nonneg : 0 ≤ g p₀ := decodingSuccessProb_nonneg C hp₀_icc
  have hg₀_le_one : g p₀ ≤ 1 := decodingSuccessProb_le_one C hp₀_icc
  have hg₁_nonneg : 0 ≤ g p₁ := decodingSuccessProb_nonneg C hp₁_icc
  have hg₁_le_one : g p₁ ≤ 1 := decodingSuccessProb_le_one C hp₁_icc
  by_cases h_pos : 0 < g p₁ ∧ g p₀ < 1
  · rcases h_pos with ⟨hg₁_pos, hg₀_lt_one⟩
    have h1g₀_pos : 0 < 1 - g p₀ := sub_pos.mpr hg₀_lt_one
    have h_anti := antitoneOn_decodingSuccessProb C
    have hp_sub : Set.Icc p₀ p₁ ⊆ Set.Icc (0 : ℝ) 1 :=
      fun p hp ↦ ⟨hp₀.trans hp.1, hp.2.trans hp₁⟩
    have hg_pos_on : ∀ p ∈ Set.Icc p₀ p₁, 0 < g p := by
      intro p hp
      exact lt_of_lt_of_le hg₁_pos (h_anti (hp_sub hp) hp₁_icc hp.2)
    have h1g_pos_on : ∀ p ∈ Set.Icc p₀ p₁, 0 < 1 - g p := by
      intro p hp
      have h_le : g p ≤ g p₀ := h_anti hp₀_icc (hp_sub hp) hp.1
      linarith
    let G : ℝ → ℝ := fun p ↦ Real.log (g p) - Real.log (1 - g p) + K * p
    have hG_deriv : ∀ p ∈ Set.Icc p₀ p₁,
        HasDerivAt G (deriv g p / (g p * (1 - g p)) + K) p := by
      intro p hp
      have hgp_deriv : HasDerivAt g (deriv g p) p :=
        (hasDerivAt_decodingSuccessProb C p).differentiableAt.hasDerivAt
      have h_log1 : HasDerivAt (fun t ↦ Real.log (g t)) (deriv g p / g p) p :=
        hgp_deriv.log (hg_pos_on p hp).ne'
      have h_sub1 : HasDerivAt (fun t ↦ 1 - g t) (0 - deriv g p) p :=
        (hasDerivAt_const p (1 : ℝ)).sub hgp_deriv
      have h_log2 : HasDerivAt (fun t ↦ Real.log (1 - g t)) ((0 - deriv g p) / (1 - g p)) p :=
        h_sub1.log (h1g_pos_on p hp).ne'
      have h_lin : HasDerivAt (fun t ↦ K * t) (K * 1) p :=
        (hasDerivAt_id p).const_mul K
      have h_raw :
          HasDerivAt G (deriv g p / g p - (0 - deriv g p) / (1 - g p) + K * 1) p :=
        (h_log1.sub h_log2).add h_lin
      refine h_raw.congr_deriv ?_
      have h1 : g p ≠ 0 := (hg_pos_on p hp).ne'
      have h2 : 1 - g p ≠ 0 := (h1g_pos_on p hp).ne'
      field_simp [h1, h2]
      ring
    have hG_cont : ContinuousOn G (Set.Icc p₀ p₁) :=
      fun p hp ↦ (hG_deriv p hp).continuousAt.continuousWithinAt
    have hG_diff : DifferentiableOn ℝ G (interior (Set.Icc p₀ p₁)) :=
      fun p hp ↦ (hG_deriv p (interior_subset hp)).differentiableAt.differentiableWithinAt
    have hG_nonpos : ∀ p ∈ interior (Set.Icc p₀ p₁), deriv G p ≤ 0 := by
      intro p hp
      have hp_sub' : p ∈ Set.Icc p₀ p₁ := interior_subset hp
      rw [(hG_deriv p hp_sub').deriv]
      have h_deriv_g : deriv g p ≤ -(1 - p) / 4 * α * (g p * (1 - g p)) :=
        deriv_decodingSuccessProb_le C hd (hp_sub hp_sub')
      have h_prod_pos : 0 < g p * (1 - g p) :=
        mul_pos (hg_pos_on p hp_sub') (h1g_pos_on p hp_sub')
      have h_div_le : deriv g p / (g p * (1 - g p)) ≤ -(1 - p) / 4 * α :=
        (div_le_iff₀ h_prod_pos).mpr h_deriv_g
      have hα_nonneg : 0 ≤ α := by
        dsimp [α]
        positivity
      have h_K_le : K ≤ (1 - p) / 4 * α :=
        mul_le_mul_of_nonneg_right (by linarith [hp_sub'.2]) hα_nonneg
      linarith
    have hG_anti : AntitoneOn G (Set.Icc p₀ p₁) :=
      antitoneOn_of_deriv_nonpos (convex_Icc p₀ p₁) hG_cont hG_diff hG_nonpos
    have hG_le : G p₁ ≤ G p₀ := hG_anti ⟨le_rfl, hp₀₁⟩ ⟨hp₀₁, le_rfl⟩ hp₀₁
    have h_log_1g1 : Real.log (1 - g p₁) ≤ 0 :=
      Real.log_nonpos (h1g_pos_on p₁ ⟨hp₀₁, le_rfl⟩).le (by linarith)
    have h_log_g0 : Real.log (g p₀) ≤ 0 :=
      Real.log_nonpos (hg_pos_on p₀ ⟨le_rfl, hp₀₁⟩).le hg₀_le_one
    have h_log_mul : Real.log (g p₁ * (1 - g p₀)) = Real.log (g p₁) + Real.log (1 - g p₀) :=
      Real.log_mul hg₁_pos.ne' h1g₀_pos.ne'
    have h_log_le : Real.log (g p₁ * (1 - g p₀)) ≤ -(1 - p₁) / 4 * α * (p₁ - p₀) := by
      dsimp [G, K] at hG_le
      linarith
    rw [← Real.exp_log (mul_pos hg₁_pos h1g₀_pos)]
    exact Real.exp_le_exp.mpr h_log_le
  · push Not at h_pos
    have h_zero : g p₁ * (1 - g p₀) = 0 := by
      by_cases hg₁_pos : 0 < g p₁
      · have hg₀_eq : g p₀ = 1 := le_antisymm hg₀_le_one (h_pos hg₁_pos)
        simp [hg₀_eq]
      · have hg₁_eq : g p₁ = 0 := le_antisymm (not_lt.mp hg₁_pos) hg₁_nonneg
        simp [hg₁_eq]
    rw [h_zero]
    exact Real.exp_nonneg _

end Papers.arxiv_2410_20020
