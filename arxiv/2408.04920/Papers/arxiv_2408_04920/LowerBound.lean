module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rikuya Hamai, Kazushi Taketsugu, Yuto
   Nakashima, Shunsuke Inenaga, Hideo Bannai, Jakub Radoszewski, "Tight bounds on the number of
   non-equivalent parameterized squares in a word", arXiv:2408.04920,
   https://arxiv.org/abs/2408.04920. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_04920.Defs
import Papers.arxiv_2408_04920.UpperBound
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.ModEq

/-!
# Tight Lower Bound for Unique Parameterized Square Prefixes and Benchmark Example

Formalizes the lower-bound construction and concrete benchmark example of `arXiv:2408.04920`
(`main.tex`, Sections 2.2 and 4):

- **Lemma 9 (`lem:lowerbound`, `main.tex` L478–490):**
  `lowerBoundWord` constructs $(c_1 \cdots c_{\sigma-1})^2 c_\sigma (c_2 \cdots c_\sigma)^2 c_1$
  of length $4\sigma - 2$ over `Fin σ` (for $\sigma \ge 1$; empty for $\sigma = 0$), and
  `exists_word_card_uniquePSquarePrefixes_eq` proves that for every $\sigma \in \mathbb{N}$ it has
  alphabet size $\sigma$ and exactly $\sigma$ parameterized square prefixes with no other
  parameterized occurrence, showing Theorem 2 (`lem:prefix-squares`) is tight.
- **Section 2.2 Example (`main.tex` L153–175):**
  `example_aabbac_ps` ($\mathit{PS}(\mathtt{aabbac}) = 4$) and `example_aabbac_ps_strict`
  ($\mathit{PS}'(\mathtt{aabbac}) = 3$).
-/

public section

namespace Papers.arxiv_2408_04920

section LowerBound

/-- The character at 0-based index `i < 4 * d + 2` in the word
$(c_1 \cdots c_d)^2 c_{d+1} (c_2 \cdots c_{d+1})^2 c_1$ over `Fin (d + 1)` for `d ≥ 1`. -/
private def lowerBoundChar (d : ℕ) (hd : 1 ≤ d) (i : Fin (4 * d + 2)) : Fin (d + 1) :=
  if i.1 < 2 * d then
    ⟨i.1 % d, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (Nat.le_succ d)⟩
  else if i.1 = 2 * d then
    ⟨d, Nat.lt_succ_self d⟩
  else if i.1 < 4 * d + 1 then
    ⟨(i.1 - (2 * d + 1)) % d + 1, by
      have := Nat.mod_lt (i.1 - (2 * d + 1)) (show 0 < d by omega)
      omega⟩
  else
    ⟨0, Nat.succ_pos d⟩

/-- Explicit extremal string $(c_1 \cdots c_{\sigma-1})^2 c_\sigma (c_2 \cdots c_\sigma)^2 c_1$
over `Fin σ` for **Lemma 9 (`lem:lowerbound`, `main.tex` L488)** (empty for $\sigma = 0$,
`[0, 0]` for $\sigma = 1$). -/
def lowerBoundWord : (σ : ℕ) → List (Fin σ)
  | 0 => []
  | 1 => [⟨0, by omega⟩, ⟨0, by omega⟩]
  | d' + 2 => List.ofFn (lowerBoundChar (d' + 1) (by omega))

private theorem lowerBoundChar_mid {d : ℕ} (hd : 1 ≤ d) {i : ℕ}
    (hlo : d + 1 ≤ i) (hhi : i ≤ 4 * d) :
    (lowerBoundChar d hd ⟨i, by omega⟩).1 = (i - (d + 1)) % d + 1 := by
  by_cases h1 : i < 2 * d
  · simp only [lowerBoundChar, h1, ↓reduceIte]
    have hlt : i - (d + 1) < d := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hmod : i % d = i - d := by
      have hsub : i = (i - d) + d := by omega
      conv_lhs => rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · by_cases h2 : i = 2 * d
    · subst h2
      have hnot : ¬ (2 * d < 2 * d) := by omega
      simp only [lowerBoundChar, hnot, ↓reduceIte]
      have hsub : 2 * d - (d + 1) = d - 1 := by omega
      rw [hsub, Nat.mod_eq_of_lt (by omega)]
      omega
    · have h3 : i < 4 * d + 1 := by omega
      simp only [lowerBoundChar, h1, h2, h3, ↓reduceIte]
      have hsub : i - (d + 1) = (i - (2 * d + 1)) + d := by omega
      rw [hsub, Nat.add_mod_right]

private theorem mod_eq_iff_add_mod_eq {d m a b : ℕ} :
    a % d = b % d ↔ (m + a) % d = (m + b) % d := by
  constructor
  · intro h
    exact Nat.ModEq.add_left m h
  · intro h
    exact Nat.ModEq.add_left_cancel' m h

/-- **Lemma 9 (`lem:lowerbound`, `main.tex` L478–490):**
For every $\sigma \in \mathbb{N}$, there exists a string over an alphabet of size $\sigma$ that
contains all $\sigma$ characters and has exactly $\sigma$ prefixes which are parameterized squares
and have no other parameterized occurrence in the string. -/
theorem exists_word_card_uniquePSquarePrefixes_eq (σ : ℕ) :
    ∃ s : List (Fin σ),
      (alphabet s).card = σ ∧ (uniquePSquarePrefixes s).card = σ := by
  refine ⟨lowerBoundWord σ, ?_⟩
  cases σ with
  | zero =>
    refine ⟨by simp only [lowerBoundWord, alphabet_nil, Finset.card_empty], ?_⟩
    have hempty : uniquePSquarePrefixes ([] : List (Fin 0)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [mem_uniquePSquarePrefixes_iff] at hw
      exact hw.2.1.ne_nil (List.prefix_nil.mp hw.1)
    rw [lowerBoundWord, hempty, Finset.card_empty]
  | succ n =>
    cases n with
    | zero =>
      let z : Fin 1 := ⟨0, by omega⟩
      have hα : (alphabet ([z, z] : List (Fin 1))).card = 1 := by
        have h : alphabet ([z, z] : List (Fin 1)) = {z} := by
          ext c
          simp only [mem_alphabet_iff, List.mem_cons, List.not_mem_nil, or_false, or_self,
            Finset.mem_singleton]
        rw [h, Finset.card_singleton]
      have hmem : [z, z] ∈ uniquePSquarePrefixes ([z, z] : List (Fin 1)) := by
        rw [mem_uniquePSquarePrefixes_iff]
        refine ⟨List.prefix_refl _,
          IsParameterizedSquare.mk (by decide) rfl (ParameterizedEquiv.refl [z]),
          hasNoOtherPOccurrence_iff.mpr ?_⟩
        intro j hj hle
        simp only [List.length_cons, List.length_nil] at hle
        omega
      have hge : 1 ≤ (uniquePSquarePrefixes ([z, z] : List (Fin 1))).card :=
        Finset.one_le_card.mpr ⟨[z, z], hmem⟩
      have hle : (uniquePSquarePrefixes ([z, z] : List (Fin 1))).card ≤ 1 := by
        have := card_uniquePSquarePrefixes_le ([z, z] : List (Fin 1))
        omega
      exact ⟨hα, le_antisymm hle hge⟩
    | succ d' =>
      set d : ℕ := d' + 1
      have hd : 1 ≤ d := by omega
      set w : List (Fin (d + 1)) := List.ofFn (lowerBoundChar d hd)
      have hw_len : w.length = 4 * d + 2 := List.length_ofFn
      have hw_get : ∀ (i : ℕ) (hi : i < 4 * d + 2),
          w[i]'(hw_len ▸ hi) = lowerBoundChar d hd ⟨i, hi⟩ := by
        intro i hi
        simp only [w, List.getElem_ofFn]
      -- 1. Alphabet size is d + 1 = σ.
      have hα_univ : alphabet w = Finset.univ := by
        ext a
        simp only [mem_alphabet_iff, Finset.mem_univ, iff_true]
        by_cases ha : a.1 < d
        · have hidx : a.1 < 4 * d + 2 := by omega
          have heq : w[a.1]'(hw_len ▸ hidx) = a := by
            rw [hw_get a.1 hidx]
            apply Fin.ext
            have ha2d : a.1 < 2 * d := by omega
            simp only [lowerBoundChar, ha2d, ↓reduceIte]
            exact Nat.mod_eq_of_lt ha
          rw [← heq]
          exact List.getElem_mem _
        · have had : a.1 = d := by omega
          have hidx : 2 * d < 4 * d + 2 := by omega
          have heq : w[2 * d]'(hw_len ▸ hidx) = a := by
            rw [hw_get (2 * d) hidx]
            apply Fin.ext
            have hnot : ¬ (2 * d < 2 * d) := by omega
            simp only [lowerBoundChar, hnot, ↓reduceIte]
            exact had.symm
          rw [← heq]
          exact List.getElem_mem _
      have hα_card : (alphabet w).card = d + 1 := by
        rw [hα_univ, Finset.card_univ, Fintype.card_fin]
      -- 2. Construct σ = d + 1 distinct unique parameterized square prefixes of w.
      let prefOf : Fin (d + 1) → List (Fin (d + 1)) := fun m ↦ w.take (2 * (d + 1 + m.1))
      have hpref_len : ∀ m : Fin (d + 1), (prefOf m).length = 2 * (d + 1 + m.1) := fun m ↦
        List.length_take_of_le (by rw [hw_len]; omega)
      have hpref_inj : Function.Injective prefOf := by
        intro m₁ m₂ heq
        have hlen := congrArg List.length heq
        rw [hpref_len m₁, hpref_len m₂] at hlen
        exact Fin.ext (by omega)
      have hpref_mem : ∀ m : Fin (d + 1), prefOf m ∈ uniquePSquarePrefixes w := by
        intro m
        rw [mem_uniquePSquarePrefixes_iff]
        set L : ℕ := d + 1 + m.1
        refine ⟨List.take_prefix _ w, ?_, hasNoOtherPOccurrence_iff.mpr ?_⟩
        · -- IsParameterizedSquare (w.take (2 * L))
          have hne : prefOf m ≠ [] := by
            intro hnil
            have := hpref_len m
            rw [hnil, List.length_nil] at this
            omega
          refine IsParameterizedSquare.mk hne (x := w.take L) (y := (w.drop L).take L) ?_ ?_
          · dsimp only [prefOf]
            have h1 : w.take (2 * L) = (w.take (2 * L)).take L ++ (w.take (2 * L)).drop L :=
              (List.take_append_drop L _).symm
            rw [h1, List.take_take, min_eq_left (by omega), List.drop_take]
            congr 2
            omega
          · rw [parameterizedEquiv_iff_getElem]
            have hlen1 : (w.take L).length = L := List.length_take_of_le (by rw [hw_len]; omega)
            have hlen2 : ((w.drop L).take L).length = L :=
              List.length_take_of_le (by rw [List.length_drop, hw_len]; omega)
            refine ⟨by rw [hlen1, hlen2], fun i j hi hj ↦ ?_⟩
            have hiL : i < L := by omega
            have hjL : j < L := by omega
            simp only [List.getElem_take, List.getElem_drop]
            by_cases hmd : m.1 = d
            · -- Full string: L = 2 * d + 1, second half is cyclic shift (+1 mod (d+1)) of first.
              have hshift : ∀ (t : ℕ) (ht : t < 2 * d + 1),
                  (w[L + t]'(by rw [hw_len]; omega)).1 =
                    ((w[t]'(by rw [hw_len]; omega)).1 + 1) % (d + 1) := by
                intro t ht
                rw [hw_get (L + t) (by omega), hw_get t (by omega)]
                by_cases ht2d : t < 2 * d
                · have hlo : d + 1 ≤ L + t := by omega
                  have hhi : L + t ≤ 4 * d := by omega
                  rw [lowerBoundChar_mid hd hlo hhi]
                  simp only [lowerBoundChar, ht2d, ↓reduceIte]
                  have hsub : L + t - (d + 1) = t + d := by omega
                  rw [hsub, Nat.add_mod_right]
                  have hlt : t % d + 1 < d + 1 := by
                    have := Nat.mod_lt t (show 0 < d by omega)
                    omega
                  rw [Nat.mod_eq_of_lt hlt]
                · have ht_eq : t = 2 * d := by omega
                  subst ht_eq
                  have hnot1 : ¬ (L + 2 * d < 2 * d) := by omega
                  have hnot2 : ¬ (L + 2 * d = 2 * d) := by omega
                  have hnot3 : ¬ (L + 2 * d < 4 * d + 1) := by omega
                  have hnot4 : ¬ (2 * d < 2 * d) := by omega
                  simp only [lowerBoundChar, hnot1, hnot2, hnot3, hnot4, ↓reduceIte,
                    Nat.mod_self]
              have hs1 := hshift i (by omega)
              have hs2 := hshift j (by omega)
              have hlt1 : (w[i]'(by rw [hw_len]; omega)).1 < d + 1 :=
                (w[i]'(by rw [hw_len]; omega)).2
              have hlt2 : (w[j]'(by rw [hw_len]; omega)).1 < d + 1 :=
                (w[j]'(by rw [hw_len]; omega)).2
              constructor
              · intro heq
                apply Fin.ext
                rw [hs1, hs2, congrArg Fin.val heq]
              · intro heq
                have hval := congrArg Fin.val heq
                rw [hs1, hs2] at hval
                apply Fin.ext
                have hmod := Nat.ModEq.add_right_cancel' 1 (show (w[i]'(by rw [hw_len]; omega)).1 +
                  1 ≡
                  (w[j]'(by rw [hw_len]; omega)).1 + 1 [MOD d + 1] from hval)
                rwa [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
            · -- Proper prefix: L ≤ 2 * d; x[i] = i % d and y[i] = (m + i) % d + 1.
              have hL_le : L ≤ 2 * d := by omega
              have hx_val : ∀ (t : ℕ) (ht : t < L),
                  (w[t]'(by rw [hw_len]; omega)).1 = t % d := by
                intro t ht
                rw [hw_get t (by omega)]
                have ht2d : t < 2 * d := by omega
                simp only [lowerBoundChar, ht2d, ↓reduceIte]
              have hy_val : ∀ (t : ℕ) (ht : t < L),
                  (w[L + t]'(by rw [hw_len]; omega)).1 = (m.1 + t) % d + 1 := by
                intro t ht
                rw [hw_get (L + t) (by omega), lowerBoundChar_mid hd (by omega) (by omega)]
                have hsub : L + t - (d + 1) = m.1 + t := by omega
                rw [hsub]
              constructor
              · intro heq
                apply Fin.ext
                have hval := congrArg Fin.val heq
                rw [hx_val i hiL, hx_val j hjL] at hval
                rw [hy_val i hiL, hy_val j hjL]
                have hmod := (mod_eq_iff_add_mod_eq (m := m.1)).mp hval
                omega
              · intro heq
                apply Fin.ext
                have hval := congrArg Fin.val heq
                rw [hy_val i hiL, hy_val j hjL] at hval
                rw [hx_val i hiL, hx_val j hjL]
                exact (mod_eq_iff_add_mod_eq (m := m.1)).mpr (by omega)
        · -- HasNoOtherPOccurrence w (prefOf m)
          intro j hj_pos hj_le hpeq
          rw [hpref_len m] at hj_le
          by_cases hmd : m.1 = d
          · rw [hw_len] at hj_le
            omega
          · have h2d_lt : 2 * d < (prefOf m).length := by
              rw [hpref_len m]
              omega
            have hd_lt : d < (prefOf m).length := by omega
            have hiff := hpeq.getElem_eq_iff hd_lt h2d_lt
            simp only [prefOf, List.getElem_take, List.getElem_drop] at hiff
            have hne_lhs : w[d]'(by rw [hw_len]; omega) ≠ w[2 * d]'(by rw [hw_len]; omega) := by
              intro h
              have hval := congrArg Fin.val h
              rw [hw_get d (by omega), hw_get (2 * d) (by omega)] at hval
              have hlt_d : d < 2 * d := by omega
              have hnot_2d : ¬ (2 * d < 2 * d) := by omega
              simp only [lowerBoundChar, hlt_d, hnot_2d, ↓reduceIte, Nat.mod_self] at hval
              omega
            have heq_rhs : w[j + d]'(by rw [hw_len]; omega) =
                w[j + 2 * d]'(by rw [hw_len]; omega) := by
              apply Fin.ext
              rw [hw_get (j + d) (by omega), hw_get (j + 2 * d) (by omega)]
              rw [hw_len] at hj_le
              have hlo1 : d + 1 ≤ j + d := by omega
              have hhi1 : j + d ≤ 4 * d := by omega
              have hlo2 : d + 1 ≤ j + 2 * d := by omega
              have hhi2 : j + 2 * d ≤ 4 * d := by omega
              rw [lowerBoundChar_mid hd hlo1 hhi1, lowerBoundChar_mid hd hlo2 hhi2]
              have hsub : j + 2 * d - (d + 1) = (j + d - (d + 1)) + d := by omega
              rw [hsub, Nat.add_mod_right]
            exact hne_lhs (hiff.mpr heq_rhs)
      have himg_sub : (Finset.univ : Finset (Fin (d + 1))).image prefOf ⊆
          uniquePSquarePrefixes w := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨m, _, rfl⟩
        exact hpref_mem m
      have hge : d + 1 ≤ (uniquePSquarePrefixes w).card := by
        calc d + 1 = (Finset.univ : Finset (Fin (d + 1))).card := by
              rw [Finset.card_univ, Fintype.card_fin]
          _ = ((Finset.univ : Finset (Fin (d + 1))).image prefOf).card :=
              (Finset.card_image_of_injective _ hpref_inj).symm
          _ ≤ (uniquePSquarePrefixes w).card := Finset.card_le_card himg_sub
      have hle : (uniquePSquarePrefixes w).card ≤ d + 1 := by
        simpa only [hα_card] using card_uniquePSquarePrefixes_le w
      exact ⟨hα_card, le_antisymm hle hge⟩

end LowerBound

section BenchmarkExample

private abbrev exWord : List (Fin 3) := [0, 0, 1, 1, 0, 2]

private theorem ex_peq_00_11 : ParameterizedEquiv ([0, 0] : List (Fin 3)) [1, 1] :=
  ParameterizedEquiv.of_map (Equiv.swap 0 1) (by decide)

private theorem ex_peq_01_10 : ParameterizedEquiv ([0, 1] : List (Fin 3)) [1, 0] :=
  ParameterizedEquiv.of_map (Equiv.swap 0 1) (by decide)

private theorem ex_peq_01_02 : ParameterizedEquiv ([0, 1] : List (Fin 3)) [0, 2] :=
  ParameterizedEquiv.of_map (Equiv.swap 1 2) (by decide)

private theorem ex_not_peq_00_01 : ¬ ParameterizedEquiv ([0, 0] : List (Fin 3)) [0, 1] := by
  intro h
  have hiff := h.getElem_eq_iff (i := 0) (j := 1) (by decide) (by decide)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, true_iff] at hiff
  exact absurd hiff (by decide)

private theorem ex_not_peq_0011_0110 :
    ¬ ParameterizedEquiv ([0, 0, 1, 1] : List (Fin 3)) [0, 1, 1, 0] := by
  intro h
  have hiff := h.getElem_eq_iff (i := 0) (j := 1) (by decide) (by decide)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, true_iff] at hiff
  exact absurd hiff (by decide)

private theorem ex_not_sq_1102 : ¬ IsParameterizedSquare ([1, 1, 0, 2] : List (Fin 3)) := by
  intro h
  rcases h.exists_split with ⟨x, y, hxy, heq⟩
  have hxlen : x.length = 2 := by
    have h1 := congrArg List.length hxy
    have h2 := heq.length_eq
    simp only [List.length_append, List.length_cons, List.length_nil] at h1
    omega
  have hx : x = [1, 1] := by
    have := congrArg (List.take 2) hxy
    rw [List.take_left' hxlen] at this
    exact this.symm
  have hy : y = [0, 2] := by
    have := congrArg (List.drop 2) hxy
    rw [List.drop_left' hxlen] at this
    exact this.symm
  subst hx hy
  have hiff := heq.getElem_eq_iff (i := 0) (j := 1) (by decide) (by decide)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, true_iff] at hiff
  exact absurd hiff (by decide)

private theorem ex_not_sq_aabbac : ¬ IsParameterizedSquare exWord := by
  intro h
  rcases h.exists_split with ⟨x, y, hxy, heq⟩
  have hxlen : x.length = 3 := by
    have h1 := congrArg List.length hxy
    have h2 := heq.length_eq
    simp only [exWord, List.length_append, List.length_cons, List.length_nil] at h1
    omega
  have hx : x = [0, 0, 1] := by
    have := congrArg (List.take 3) hxy
    rw [List.take_left' hxlen] at this
    exact this.symm
  have hy : y = [1, 0, 2] := by
    have := congrArg (List.drop 3) hxy
    rw [List.drop_left' hxlen] at this
    exact this.symm
  subst hx hy
  have hiff := heq.getElem_eq_iff (i := 0) (j := 1) (by decide) (by decide)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, true_iff] at hiff
  exact absurd hiff (by decide)

private theorem ex_not_sq_odd {w : List (Fin 3)} (hodd : w.length % 2 = 1) :
    ¬ IsParameterizedSquare w := by
  intro h
  rcases h.exists_split with ⟨x, y, rfl, heq⟩
  have := heq.length_eq
  simp only [List.length_append] at hodd
  omega

private theorem ex_not_strict_const (c : Fin 3) :
    ¬ IsStrictParameterizedSquare ([c, c] : List (Fin 3)) := by
  intro h
  rcases h.exists_split with ⟨x, y, hxy, heq, hne⟩
  have hxlen : x.length = 1 := by
    have h1 := congrArg List.length hxy
    have h2 := heq.length_eq
    simp only [List.length_append, List.length_cons, List.length_nil] at h1
    omega
  have hx : x = [c] := by
    have := congrArg (List.take 1) hxy
    rw [List.take_left' hxlen] at this
    exact this.symm
  have hy : y = [c] := by
    have := congrArg (List.drop 1) hxy
    rw [List.drop_left' hxlen] at this
    exact this.symm
  exact hne (by rw [hx, hy])

/-- **Section 2.2 Benchmark Example (`main.tex` L153–168):**
For $s = \mathtt{aabbac}$ (encoded over `Fin 3`), $\mathit{PS}(s) = 4$, corresponding to the four
equivalence classes $[\mathtt{aa}], [\mathtt{ab}], [\mathtt{aabb}], [\mathtt{abba}]$. -/
theorem example_aabbac_ps :
    numNonEquivParameterizedSquares ([0, 0, 1, 1, 0, 2] : List (Fin 3)) = 4 := by
  classical
  rw [numNonEquivParameterizedSquares_eq_card]
  let q := Quotient.mk (parameterizedSetoid (Fin 3))
  let R : Finset (Quotient (parameterizedSetoid (Fin 3))) :=
    {q [0, 0], q [0, 1], q [0, 0, 1, 1], q [0, 1, 1, 0]}
  have heq_set : pSquareClasses exWord = R := by
    ext c
    simp only [R, mem_pSquareClasses_iff, mem_parameterizedSquares_iff, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨w, ⟨hsub, hsq⟩, rfl⟩
      rcases hsub with ⟨u, v, huv⟩
      have hw_ge2 : 2 ≤ w.length := hsq.two_le_length
      have hw_even : w.length % 2 = 0 := by
        by_contra h
        exact ex_not_sq_odd (by omega) hsq
      have hw_eq : w = (exWord.drop u.length).take w.length := by
        rw [← huv, List.append_assoc, List.drop_left, List.take_left]
      have hu_le : u.length + w.length ≤ 6 := by
        have := congrArg List.length huv
        simp only [exWord, List.length_append, List.length_cons, List.length_nil] at this
        omega
      have hlen_cases : w.length = 2 ∨ w.length = 4 ∨ w.length = 6 := by omega
      rcases hlen_cases with h2 | h4 | h6
      · rw [h2] at hw_eq hu_le
        have hu_cases : u.length = 0 ∨ u.length = 1 ∨ u.length = 2 ∨
            u.length = 3 ∨ u.length = 4 := by omega
        rcases hu_cases with h | h | h | h | h <;> rw [h] at hw_eq <;>
          simp only [exWord, List.drop, List.take] at hw_eq <;> subst hw_eq
        · left; rfl
        · right; left; rfl
        · left; exact quotient_mk_eq_iff.mpr ex_peq_00_11.symm
        · right; left; exact quotient_mk_eq_iff.mpr ex_peq_01_10.symm
        · right; left; exact quotient_mk_eq_iff.mpr ex_peq_01_02.symm
      · rw [h4] at hw_eq hu_le
        have hu_cases : u.length = 0 ∨ u.length = 1 ∨ u.length = 2 := by omega
        rcases hu_cases with h | h | h <;> rw [h] at hw_eq <;>
          simp only [exWord, List.drop, List.take] at hw_eq <;> subst hw_eq
        · right; right; left; rfl
        · right; right; right; rfl
        · exact absurd hsq ex_not_sq_1102
      · rw [h6] at hw_eq hu_le
        have h0 : u.length = 0 := by omega
        rw [h0] at hw_eq
        simp only [exWord, List.drop, List.take] at hw_eq
        subst hw_eq
        exact absurd hsq ex_not_sq_aabbac
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨[0, 0], ⟨⟨[], [1, 1, 0, 2], rfl⟩,
          IsParameterizedSquare.mk (by decide) (x := [0]) (y := [0]) rfl
            (ParameterizedEquiv.refl [0])⟩, rfl⟩
      · exact ⟨[0, 1], ⟨⟨[0], [1, 0, 2], rfl⟩,
          IsParameterizedSquare.mk (by decide) (x := [0]) (y := [1]) rfl
            (ParameterizedEquiv.of_map (Equiv.swap 0 1) (by decide))⟩, rfl⟩
      · exact ⟨[0, 0, 1, 1], ⟨⟨[], [0, 2], rfl⟩,
          IsParameterizedSquare.mk (by decide) (x := [0, 0]) (y := [1, 1]) rfl
            ex_peq_00_11⟩, rfl⟩
      · exact ⟨[0, 1, 1, 0], ⟨⟨[0], [2], rfl⟩,
          IsParameterizedSquare.mk (by decide) (x := [0, 1]) (y := [1, 0]) rfl
            ex_peq_01_10⟩, rfl⟩
  change (pSquareClasses exWord).card = 4
  rw [heq_set]
  have h12 : q [0, 0] ≠ q [0, 1] := fun h ↦ ex_not_peq_00_01 (quotient_mk_eq_iff.mp h)
  have h13 : q [0, 0] ≠ q [0, 0, 1, 1] := fun h ↦ by
    have := (quotient_mk_eq_iff.mp h).length_eq
    simp only [List.length_cons, List.length_nil] at this; omega
  have h14 : q [0, 0] ≠ q [0, 1, 1, 0] := fun h ↦ by
    have := (quotient_mk_eq_iff.mp h).length_eq
    simp only [List.length_cons, List.length_nil] at this; omega
  have h23 : q [0, 1] ≠ q [0, 0, 1, 1] := fun h ↦ by
    have := (quotient_mk_eq_iff.mp h).length_eq
    simp only [List.length_cons, List.length_nil] at this; omega
  have h24 : q [0, 1] ≠ q [0, 1, 1, 0] := fun h ↦ by
    have := (quotient_mk_eq_iff.mp h).length_eq
    simp only [List.length_cons, List.length_nil] at this; omega
  have h34 : q [0, 0, 1, 1] ≠ q [0, 1, 1, 0] :=
    fun h ↦ ex_not_peq_0011_0110 (quotient_mk_eq_iff.mp h)
  simp only [R, Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
    Finset.card_singleton, h12, h13, h14, h23, h24, h34, or_self, not_false_eq_true]

/-- **Section 2.2 Benchmark Example (`main.tex` L175):**
For $s = \mathtt{aabbac}$ (encoded over `Fin 3`), $\mathit{PS}'(s) = 3$, corresponding to the three
non-standard equivalence classes $[\mathtt{ab}], [\mathtt{aabb}], [\mathtt{abba}]$. -/
theorem example_aabbac_ps_strict :
    numNonEquivStrictParameterizedSquares ([0, 0, 1, 1, 0, 2] : List (Fin 3)) = 3 := by
  classical
  rw [numNonEquivStrictParameterizedSquares_eq_card]
  let q := Quotient.mk (parameterizedSetoid (Fin 3))
  let R : Finset (Quotient (parameterizedSetoid (Fin 3))) :=
    {q [0, 1], q [0, 0, 1, 1], q [0, 1, 1, 0]}
  have heq_set : strictPSquareClasses exWord = R := by
    ext c
    simp only [R, mem_strictPSquareClasses_iff, mem_strictParameterizedSquares_iff,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨w, ⟨hsub, hssq⟩, rfl⟩
      have hsq := hssq.isParameterizedSquare
      rcases hsub with ⟨u, v, huv⟩
      have hw_ge2 : 2 ≤ w.length := hsq.two_le_length
      have hw_even : w.length % 2 = 0 := by
        by_contra h
        exact ex_not_sq_odd (by omega) hsq
      have hw_eq : w = (exWord.drop u.length).take w.length := by
        rw [← huv, List.append_assoc, List.drop_left, List.take_left]
      have hu_le : u.length + w.length ≤ 6 := by
        have := congrArg List.length huv
        simp only [exWord, List.length_append, List.length_cons, List.length_nil] at this
        omega
      have hlen_cases : w.length = 2 ∨ w.length = 4 ∨ w.length = 6 := by omega
      rcases hlen_cases with h2 | h4 | h6
      · rw [h2] at hw_eq hu_le
        have hu_cases : u.length = 0 ∨ u.length = 1 ∨ u.length = 2 ∨
            u.length = 3 ∨ u.length = 4 := by omega
        rcases hu_cases with h | h | h | h | h <;> rw [h] at hw_eq <;>
          simp only [exWord, List.drop, List.take] at hw_eq <;> subst hw_eq
        · exact absurd hssq (ex_not_strict_const 0)
        · left; rfl
        · exact absurd hssq (ex_not_strict_const 1)
        · left; exact quotient_mk_eq_iff.mpr ex_peq_01_10.symm
        · left; exact quotient_mk_eq_iff.mpr ex_peq_01_02.symm
      · rw [h4] at hw_eq hu_le
        have hu_cases : u.length = 0 ∨ u.length = 1 ∨ u.length = 2 := by omega
        rcases hu_cases with h | h | h <;> rw [h] at hw_eq <;>
          simp only [exWord, List.drop, List.take] at hw_eq <;> subst hw_eq
        · right; left; rfl
        · right; right; rfl
        · exact absurd hsq ex_not_sq_1102
      · rw [h6] at hw_eq hu_le
        have h0 : u.length = 0 := by omega
        rw [h0] at hw_eq
        simp only [exWord, List.drop, List.take] at hw_eq
        subst hw_eq
        exact absurd hsq ex_not_sq_aabbac
    · rintro (rfl | rfl | rfl)
      · exact ⟨[0, 1], ⟨⟨[0], [1, 0, 2], rfl⟩,
          IsStrictParameterizedSquare.mk (by decide) (x := [0]) (y := [1]) rfl
            (ParameterizedEquiv.of_map (Equiv.swap 0 1) (by decide)) (by decide)⟩, rfl⟩
      · exact ⟨[0, 0, 1, 1], ⟨⟨[], [0, 2], rfl⟩,
          IsStrictParameterizedSquare.mk (by decide) (x := [0, 0]) (y := [1, 1]) rfl
            ex_peq_00_11 (by decide)⟩, rfl⟩
      · exact ⟨[0, 1, 1, 0], ⟨⟨[0], [2], rfl⟩,
          IsStrictParameterizedSquare.mk (by decide) (x := [0, 1]) (y := [1, 0]) rfl
            ex_peq_01_10 (by decide)⟩, rfl⟩
  change (strictPSquareClasses exWord).card = 3
  rw [heq_set]
  have h23 : q [0, 1] ≠ q [0, 0, 1, 1] := fun h ↦ by
    have := (quotient_mk_eq_iff.mp h).length_eq
    simp only [List.length_cons, List.length_nil] at this; omega
  have h24 : q [0, 1] ≠ q [0, 1, 1, 0] := fun h ↦ by
    have := (quotient_mk_eq_iff.mp h).length_eq
    simp only [List.length_cons, List.length_nil] at this; omega
  have h34 : q [0, 0, 1, 1] ≠ q [0, 1, 1, 0] :=
    fun h ↦ ex_not_peq_0011_0110 (quotient_mk_eq_iff.mp h)
  simp only [R, Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
    Finset.card_singleton, h23, h24, h34, or_self, not_false_eq_true]

end BenchmarkExample

end Papers.arxiv_2408_04920
