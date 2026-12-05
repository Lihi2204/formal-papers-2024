module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Nilsson, "The Pattern Complexity of
   the 2-Dimensional Paperfolding Sequence", arXiv:2409.03068v1 (arXiv:2409.03068),
   https://arxiv.org/abs/2409.03068. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03068.PhaseCounts

/-!
# Bijective Pattern Extensions for Level-1 and Level-2 Phase Sets

This module formalizes the bijective pattern extension theorems for the level-1 `patternsPijT`
and level-2 `patternsQijT` phase-split subpattern sets of the 2-dimensional paperfolding grid
`infT`, together with the resulting equality chains among the phase-count sequences `termA`,
`termB`, and `termC` in Lean under standard Lean axioms:

1. Local row and column determination rules on `4 × 4` images `muSubst x` for `x ∈ patternsInfT 2 2`
   and general top and right unique extension bijections on `patternsPijT`.
2. The `3 × 3`-to-`4 × 4` extension example, all individual even/odd equalities among `termA`,
   `termB`, and `termC`, their bundled 6-part summary `first_abc_equalities`, and the mod-4
   corollary `abc_equalities_four_mul`.
3. Local four-sided determination rules on `8 × 8` images `mu2Subst x` for `x ∈ patternsInfT 2 2`,
   proving the unique `(4n + 1) × (4n + 2)`-to-`(4n + 7) × (4n + 7)` extension bijection from
   `patternsQijT 4 4` to `patternsQijT 1 2` and its `5 × 6`-to-`11 × 11` specialization.

## Main declarations

* `Papers.«arxiv-2409.03068».existsUnique_patternsPijT_top_ext`,
  `Papers.«arxiv-2409.03068».card_patternsPijT_two_eq_one_succ`,
  `Papers.«arxiv-2409.03068».existsUnique_patternsPijT_right_ext`,
  `Papers.«arxiv-2409.03068».card_patternsPijT_eq_right_succ`
* `Papers.«arxiv-2409.03068».existsUnique_patternsPijT_one_one_four_ext`,
  `Papers.«arxiv-2409.03068».card_patternsPijT_two_one_three_eq_one_one_four`,
  `Papers.«arxiv-2409.03068».termA_two_one_three_eq_one_one_four`
* `Papers.«arxiv-2409.03068».first_abc_equalities`,
  `Papers.«arxiv-2409.03068».abc_equalities_four_mul`
* `Papers.«arxiv-2409.03068».existsUnique_patternsQijT_ext`,
  `Papers.«arxiv-2409.03068».card_patternsQijT_four_four_eq_one_two`,
  `Papers.«arxiv-2409.03068».existsUnique_patternsQijT_eleven_ext`,
  `Papers.«arxiv-2409.03068».card_patternsQijT_five_six_eq_eleven`

## Source correspondence

* Section 4 (`\label{sec:extensions}`): Example 4.1 (`\label{ex:extendsion}`), Lemma 4.2
  (`\label{lemma:first_abc_equalties}`), Corollary 4.3 (`\label{cor:abcEqualities}`), Example 4.4
  (`\label{ex:extendsionQ}`), Lemma 4.5 (`\label{lemma:Qextensions}`), and Figures 6--13
  (`arXiv:2409.03068v1`).
-/

public section

namespace Papers.arxiv_2409_03068

/-! ### 1. Lookup Certificates and Local `P`-Determination on `muSubst` -/

private def lookupNat : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (k, v) :: rest, key => if k == key then v else lookupNat rest key

private def pack2 (a b : LetterA) : ℕ := a.toFin16.1 + 16 * b.toFin16.1
private def pack3 (a b c : LetterA) : ℕ := a.toFin16.1 + 16 * pack2 b c
private def pack4 (a b c d : LetterA) : ℕ := a.toFin16.1 + 16 * pack3 b c d
private def pack6 (a b c d e f : LetterA) : ℕ :=
  a.toFin16.1 + 16 * (b.toFin16.1 + 16 * pack4 c d e f)

private theorem letterA_eq_of_toFin16_val {a₁ a₂ : LetterA} (h : a₁.toFin16.1 = a₂.toFin16.1) :
    a₁ = a₂ := LetterA.equivFin16.injective (Fin.ext h)

private theorem pack_step_inj {a₁ a₂ : LetterA} {m₁ m₂ : ℕ}
    (h : a₁.toFin16.1 + 16 * m₁ = a₂.toFin16.1 + 16 * m₂) : a₁ = a₂ ∧ m₁ = m₂ := by
  have h1 := a₁.toFin16.2; have h2 := a₂.toFin16.2
  exact ⟨letterA_eq_of_toFin16_val (by omega), by omega⟩

private theorem pack2_inj {a₁ b₁ a₂ b₂ : LetterA} (h : pack2 a₁ b₁ = pack2 a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ :=
  let ⟨ha, hb⟩ := pack_step_inj h; ⟨ha, letterA_eq_of_toFin16_val hb⟩

private theorem pack3_inj {a₁ b₁ c₁ a₂ b₂ c₂ : LetterA} (h : pack3 a₁ b₁ c₁ = pack3 a₂ b₂ c₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ :=
  let ⟨ha, hbc⟩ := pack_step_inj h; ⟨ha, pack2_inj hbc⟩

private theorem pack6_inj {a₁ b₁ c₁ d₁ e₁ f₁ a₂ b₂ c₂ d₂ e₂ f₂ : LetterA}
    (h : pack6 a₁ b₁ c₁ d₁ e₁ f₁ = pack6 a₂ b₂ c₂ d₂ e₂ f₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ ∧ e₁ = e₂ ∧ f₁ = f₂ := by
  obtain ⟨ha, h1⟩ := pack_step_inj h; obtain ⟨hb, h2⟩ := pack_step_inj h1
  obtain ⟨hc, h3⟩ := pack_step_inj h2; exact ⟨ha, hb, hc, pack3_inj h3⟩

private theorem subpattern_congr_offset {α : Type*} {R C m n r₁ c₁ r₂ c₂ : ℕ}
    (X : Pattern α R C) (hr₁ : r₁ + m ≤ R) (hc₁ : c₁ + n ≤ C)
    (hr₂ : r₂ + m ≤ R) (hc₂ : c₂ + n ≤ C) (hr : r₁ = r₂) (hc : c₁ = c₂) :
    X.subpattern r₁ c₁ m n hr₁ hc₁ = X.subpattern r₂ c₂ m n hr₂ hc₂ := by subst hr; subst hc; rfl

private theorem slice2x2_mem {R C : ℕ} {X : Pattern LetterA R C} (hX : X ∈ patternsInfT R C)
    (p q : ℕ) (hp : p + 2 ≤ R) (hq : q + 2 ≤ C) : X.subpattern p q 2 2 hp hq ∈ patternsInfT 2 2 :=
  subpattern_mem_patternsInfT hX p q hp hq

private theorem card_eq_of_existsUnique_preimage {α β : Type*} {S : Finset α} {T : Finset β}
    (f : β → α) (hf : ∀ y ∈ T, f y ∈ S) (huniq : ∀ x ∈ S, ∃! y, y ∈ T ∧ f y = x) :
    S.card = T.card := by
  symm; refine Finset.card_bij (fun y _ ↦ f y) hf (fun y₁ hy₁ y₂ hy₂ heq ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨_, _, huniq'⟩ := huniq (f y₁) (hf y₁ hy₁)
    exact (huniq' y₁ ⟨hy₁, rfl⟩).trans (huniq' y₂ ⟨hy₂, heq.symm⟩).symm
  · obtain ⟨y, ⟨hy, hfy⟩, _⟩ := huniq x hx; exact ⟨y, hy, hfy⟩

private theorem muSubst_subpattern_two_apply {R C : ℕ} (X : Pattern LetterA R C)
    (p q : ℕ) (hp : p + 2 ≤ R) (hq : q + 2 ≤ C) (r c : Fin 4) :
    muSubst (X.subpattern p q 2 2 hp hq) r c =
      muSubst X ⟨2 * p + r.1, by omega⟩ ⟨2 * q + c.1, by omega⟩ := by
  simp only [expandBlock_apply, Pattern.subpattern_apply]
  rw [show (⟨(2 * p + r.1) / 2, by omega⟩ : Fin R) = ⟨p + r.1 / 2, by omega⟩ from
      Fin.ext (by dsimp only; omega),
    show (⟨(2 * q + c.1) / 2, by omega⟩ : Fin C) = ⟨q + c.1 / 2, by omega⟩ from
      Fin.ext (by dsimp only; omega),
    show (⟨(2 * p + r.1) % 2, by omega⟩ : Fin 2) = ⟨r.1 % 2, by omega⟩ from
      Fin.ext (by dsimp only; omega),
    show (⟨(2 * q + c.1) % 2, by omega⟩ : Fin 2) = ⟨c.1 % 2, by omega⟩ from
      Fin.ext (by dsimp only; omega)]

private theorem mu_entry_congr {R C : ℕ} {X₁ X₂ : Pattern LetterA R C}
    {i₁ i₂ : Fin (2 * R)} {j₁ j₂ : Fin (2 * C)} {a₁ a₂ : Fin (2 * R)} {b₁ b₂ : Fin (2 * C)}
    (h : muSubst X₁ a₁ b₁ = muSubst X₂ a₂ b₂)
    (hi₁ : i₁.1 = a₁.1) (hj₁ : j₁.1 = b₁.1) (hi₂ : i₂.1 = a₂.1) (hj₂ : j₂.1 = b₂.1) :
    muSubst X₁ i₁ j₁ = muSubst X₂ i₂ j₂ := by
  rwa [Fin.ext hi₁, Fin.ext hj₁, Fin.ext hi₂, Fin.ext hj₂]

private def topTbl : List (ℕ × ℕ) := [(6, 1), (7, 1), (14, 9), (15, 9), (22, 0), (23, 0),
  (74, 13), (75, 13), (90, 12), (91, 12), (134, 1), (135, 1), (142, 9), (143, 9), (158, 8),
  (159, 8), (194, 5), (195, 5), (210, 4), (211, 4)]

private def rightTbl : List (ℕ × ℕ) := [(5, 13), (13, 5), (20, 12), (28, 4), (98, 10), (99, 10),
  (106, 2), (107, 2), (114, 11), (115, 11), (122, 3), (123, 3), (133, 13), (141, 5), (148, 12),
  (156, 4), (226, 10), (227, 10), (234, 2), (235, 2), (242, 11), (243, 11), (250, 3), (251, 3)]

private theorem eval_codesT5 {f : ℕ → Bool} (h : (codesT5.all f) = true)
    {y : Pattern LetterA 2 2} (hy : y ∈ patternsInfT 2 2) : f (encodeA2x2 y) = true :=
  List.all_eq_true.mp h _ (mem_patternsInfT_two_two_iff_encode_mem_codesT5.mp hy)

private theorem checkTopTbl_eq : (codesT5.all fun k ↦ let g := muSubst (decodeA2x2 k)
    (List.finRange 4).all fun c ↦
      lookupNat topTbl (pack2 (g 1 c) (g 2 c)) == (g 0 c).toFin16.1) = true := by decide

private theorem checkRightTbl_eq : (codesT5.all fun k ↦ let g := muSubst (decodeA2x2 k)
    (List.finRange 4).all fun r ↦
      lookupNat rightTbl (pack2 (g r 1) (g r 2)) == (g r 3).toFin16.1) = true := by decide

private theorem muSubst_top_eq_of_two_two {y₁ y₂ : Pattern LetterA 2 2}
    (hy₁ : y₁ ∈ patternsInfT 2 2) (hy₂ : y₂ ∈ patternsInfT 2 2) (c : Fin 4)
    (h1 : muSubst y₁ 1 c = muSubst y₂ 1 c) (h2 : muSubst y₁ 2 c = muSubst y₂ 2 c) :
    muSubst y₁ 0 c = muSubst y₂ 0 c := by
  have hc₁ := List.all_eq_true.mp (eval_codesT5 checkTopTbl_eq hy₁) c (List.mem_finRange c)
  have hc₂ := List.all_eq_true.mp (eval_codesT5 checkTopTbl_eq hy₂) c (List.mem_finRange c)
  simp only [decodeA2x2_encodeA2x2, beq_iff_eq] at hc₁ hc₂
  exact letterA_eq_of_toFin16_val (by rw [← hc₁, ← hc₂, h1, h2])

private theorem muSubst_right_eq_of_two_two {y₁ y₂ : Pattern LetterA 2 2}
    (hy₁ : y₁ ∈ patternsInfT 2 2) (hy₂ : y₂ ∈ patternsInfT 2 2) (r : Fin 4)
    (h1 : muSubst y₁ r 1 = muSubst y₂ r 1) (h2 : muSubst y₁ r 2 = muSubst y₂ r 2) :
    muSubst y₁ r 3 = muSubst y₂ r 3 := by
  have hr₁ := List.all_eq_true.mp (eval_codesT5 checkRightTbl_eq hy₁) r (List.mem_finRange r)
  have hr₂ := List.all_eq_true.mp (eval_codesT5 checkRightTbl_eq hy₂) r (List.mem_finRange r)
  simp only [decodeA2x2_encodeA2x2, beq_iff_eq] at hr₁ hr₂
  exact letterA_eq_of_toFin16_val (by rw [← hr₁, ← hr₂, h1, h2])

/-! ### 2. General `P`-Extension Bijections and Even/Odd Phase-Count Equalities -/

private theorem subpattern1_top_mem_patternsPijT {j m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {v : Pattern LetterA (m + 1) n} (hv : v ∈ patternsPijT 1 j (m + 1) n) :
    v.subpattern1 2 1 m n (by decide) (by decide) (by omega) (by omega) ∈
      patternsPijT 2 j m n := by
  let R := (m + 2) / 2; let C := ((j - 1) % 2 + n + 1) / 2
  rw [patternsPijT_eq_image_of_le (m' := R) (n' := C) (by omega) hn (by omega) (by omega),
    Finset.mem_image] at hv
  obtain ⟨x, hx, rfl⟩ := hv
  rw [patternsPijT_eq_image_of_le (m' := R) (n' := C) hm hn (by omega) (by omega),
    Finset.mem_image]
  exact ⟨x, hx, by
    rw [Pattern.subpattern1_def, Pattern.subpattern_subpattern]
    exact subpattern_congr_offset (muSubst x) _ _ _ _ (by omega) (by omega)⟩

/-- Every pattern `u ∈ patternsPijT 2 j m n` (`j ∈ {1, 2}`, `m ≥ 2`, `n ≥ 1`) extends uniquely up
by one row to `v ∈ patternsPijT 1 j (m + 1) n` with `v[2, 1, m × n] = u`. -/
theorem existsUnique_patternsPijT_top_ext {j m n : ℕ}
    (hj : j ∈ ({1, 2} : Finset ℕ)) (hm : 2 ≤ m) (hn : 1 ≤ n)
    {u : Pattern LetterA m n} (hu : u ∈ patternsPijT 2 j m n) :
    ∃! v, v ∈ patternsPijT 1 j (m + 1) n ∧
      v.subpattern1 2 1 m n (by decide) (by decide) (by omega) (by omega) = u := by
  have hj12 : j = 1 ∨ j = 2 := by simpa using hj
  have hj_mod : (j - 1) % 2 = j - 1 := by omega
  let R := (m + 2) / 2; let C := max ((j + n) / 2) 2
  have h1 := patternsPijT_eq_image_of_le (i := 1) (j := j) (m := m + 1) (n := n)
    (m' := R) (n' := C) (by omega) hn (by dsimp [R]; omega) (by dsimp [C]; omega)
  have h2 := patternsPijT_eq_image_of_le (i := 2) (j := j) (m := m) (n := n)
    (m' := R) (n' := C) (by omega) hn (by dsimp [R]; omega) (by dsimp [C]; omega)
  rw [h2, Finset.mem_image] at hu; obtain ⟨x, hx, rfl⟩ := hu
  refine ⟨(muSubst x).subpattern 0 (j - 1) (m + 1) n
    (by dsimp [R]; omega) (by dsimp [C]; omega),
    ⟨by rw [h1, Finset.mem_image]
        exact ⟨x, hx, subpattern_congr_offset (muSubst x) _ _ _ _ rfl hj_mod⟩,
      by rw [Pattern.subpattern1_def, Pattern.subpattern_subpattern]
         exact subpattern_congr_offset (muSubst x) _ _ _ _ rfl hj_mod.symm⟩, ?_⟩
  rintro v' ⟨hv'_mem, hv'_sub⟩
  rw [h1, Finset.mem_image] at hv'_mem; obtain ⟨x', hx', rfl⟩ := hv'_mem
  ext r c
  by_cases hr0 : r.1 = 0
  · let q := min (((j - 1) % 2 + c.1) / 2) (C - 2)
    have hq : q + 2 ≤ C := by dsimp [q, C]; omega
    let c' : Fin 4 := ⟨(j - 1) % 2 + c.1 - 2 * q, by dsimp [q]; have := c.2; dsimp [C]; omega⟩
    have hrow1 := congr_fun₂ (congr_arg Pattern.entry hv'_sub) ⟨0, by omega⟩ c
    have hrow2 := congr_fun₂ (congr_arg Pattern.entry hv'_sub) ⟨1, by omega⟩ c
    simp only [Pattern.subpattern1_apply, Pattern.subpattern_apply] at hrow1 hrow2 ⊢
    have htop := muSubst_top_eq_of_two_two (slice2x2_mem hx' 0 q (by dsimp [R]; omega) hq)
      (slice2x2_mem hx 0 q (by dsimp [R]; omega) hq) c'
      (by rw [muSubst_subpattern_two_apply, muSubst_subpattern_two_apply]
          exact mu_entry_congr hrow1 rfl (by dsimp [c', q]; omega) rfl (by dsimp [c', q]; omega))
      (by rw [muSubst_subpattern_two_apply, muSubst_subpattern_two_apply]
          exact mu_entry_congr hrow2 rfl (by dsimp [c', q]; omega) rfl (by dsimp [c', q]; omega))
    rw [muSubst_subpattern_two_apply, muSubst_subpattern_two_apply] at htop
    exact mu_entry_congr htop (by dsimp; omega) (by dsimp [c', q]; omega)
      (by dsimp; omega) (by dsimp [c', q]; omega)
  · have hrc := congr_fun₂ (congr_arg Pattern.entry hv'_sub) ⟨r.1 - 1, by omega⟩ c
    simp only [Pattern.subpattern1_apply, Pattern.subpattern_apply] at hrc ⊢
    exact mu_entry_congr hrc (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)

/-- Top-extension cardinality identity `|P_{2,j}(T, m × n)| = |P_{1,j}(T, (m + 1) × n)|` for
`j ∈ {1, 2}`, `m ≥ 2`, and `n ≥ 1`. -/
theorem card_patternsPijT_two_eq_one_succ {j m n : ℕ}
    (hj : j ∈ ({1, 2} : Finset ℕ)) (hm : 2 ≤ m) (hn : 1 ≤ n) :
    (patternsPijT 2 j m n).card = (patternsPijT 1 j (m + 1) n).card :=
  card_eq_of_existsUnique_preimage
    (fun v ↦ v.subpattern1 2 1 m n (by decide) (by decide) (by omega) (by omega))
    (fun _ hv ↦ subpattern1_top_mem_patternsPijT (by omega) hn hv)
    (fun _ hu ↦ existsUnique_patternsPijT_top_ext hj hm hn hu)

private theorem subpattern1_right_mem_patternsPijT {i j m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) {v : Pattern LetterA m (n + 1)}
    (hv : v ∈ patternsPijT i j m (n + 1)) :
    v.subpattern1 1 1 m n (by decide) (by decide) (by omega) (by omega) ∈ patternsPijT i j m n := by
  let R := ((i - 1) % 2 + m + 1) / 2; let C := ((j - 1) % 2 + (n + 1) + 1) / 2
  rw [patternsPijT_eq_image_of_le (m' := R) (n' := C) hm (by omega) (by omega) (by omega),
    Finset.mem_image] at hv
  obtain ⟨x, hx, rfl⟩ := hv
  rw [patternsPijT_eq_image_of_le (m' := R) (n' := C) hm hn (by omega) (by omega),
    Finset.mem_image]
  exact ⟨x, hx, by
    rw [Pattern.subpattern1_def, Pattern.subpattern_subpattern]
    exact subpattern_congr_offset (muSubst x) _ _ _ _ (by omega) (by omega)⟩

/-- Every pattern `u ∈ patternsPijT i j m n` (`i, j ∈ {1, 2}`, `m ≥ 1`, `n ≥ 2`, and
`(j - 1 + n) % 2 = 1`) extends uniquely right by one column to `v ∈ patternsPijT i j m (n + 1)`
with `v[1, 1, m × n] = u`. -/
theorem existsUnique_patternsPijT_right_ext {i j m n : ℕ}
    (hi : i ∈ ({1, 2} : Finset ℕ)) (hj : j ∈ ({1, 2} : Finset ℕ))
    (hm : 1 ≤ m) (hn : 2 ≤ n) (hpar : (j - 1 + n) % 2 = 1)
    {u : Pattern LetterA m n} (hu : u ∈ patternsPijT i j m n) :
    ∃! v, v ∈ patternsPijT i j m (n + 1) ∧
      v.subpattern1 1 1 m n (by decide) (by decide) (by omega) (by omega) = u := by
  have hi12 : i = 1 ∨ i = 2 := by simpa using hi
  have hj12 : j = 1 ∨ j = 2 := by simpa using hj
  have hi_mod : (i - 1) % 2 = i - 1 := by omega
  have hj_mod : (j - 1) % 2 = j - 1 := by omega
  let R := max ((i + m) / 2) 2; let C := (j + n) / 2
  have h1 := patternsPijT_eq_image_of_le (i := i) (j := j) (m := m) (n := n + 1)
    (m' := R) (n' := C) hm (by omega) (by dsimp [R]; omega) (by dsimp [C]; omega)
  have h2 := patternsPijT_eq_image_of_le (i := i) (j := j) (m := m) (n := n)
    (m' := R) (n' := C) hm (by omega) (by dsimp [R]; omega) (by dsimp [C]; omega)
  rw [h2, Finset.mem_image] at hu; obtain ⟨x, hx, rfl⟩ := hu
  refine ⟨(muSubst x).subpattern (i - 1) (j - 1) m (n + 1)
    (by dsimp [R]; omega) (by dsimp [C]; omega),
    ⟨by rw [h1, Finset.mem_image]
        exact ⟨x, hx, subpattern_congr_offset (muSubst x) _ _ _ _ hi_mod hj_mod⟩,
      by rw [Pattern.subpattern1_def, Pattern.subpattern_subpattern]
         exact subpattern_congr_offset (muSubst x) _ _ _ _ hi_mod.symm hj_mod.symm⟩, ?_⟩
  rintro v' ⟨hv'_mem, hv'_sub⟩
  rw [h1, Finset.mem_image] at hv'_mem; obtain ⟨x', hx', rfl⟩ := hv'_mem
  ext r c
  by_cases hcn : c.1 < n
  · have hrc := congr_fun₂ (congr_arg Pattern.entry hv'_sub) r ⟨c.1, hcn⟩
    simp only [Pattern.subpattern1_apply, Pattern.subpattern_apply] at hrc ⊢
    exact mu_entry_congr hrc (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  · have hc_eq : c.1 = n := by have := c.2; omega
    let p := min (((i - 1) % 2 + r.1) / 2) (R - 2)
    have hp : p + 2 ≤ R := by dsimp [p, R]; omega
    let r' : Fin 4 := ⟨(i - 1) % 2 + r.1 - 2 * p, by dsimp [p, R]; have := r.2; omega⟩
    have hcol1 := congr_fun₂ (congr_arg Pattern.entry hv'_sub) r ⟨n - 2, by omega⟩
    have hcol2 := congr_fun₂ (congr_arg Pattern.entry hv'_sub) r ⟨n - 1, by omega⟩
    simp only [Pattern.subpattern1_apply, Pattern.subpattern_apply] at hcol1 hcol2 ⊢
    have hright := muSubst_right_eq_of_two_two (slice2x2_mem hx' p (C - 2) hp (by dsimp [C]; omega))
      (slice2x2_mem hx p (C - 2) hp (by dsimp [C]; omega)) r'
      (by rw [muSubst_subpattern_two_apply, muSubst_subpattern_two_apply]
          exact mu_entry_congr hcol1 (by dsimp [r', p]; omega) (by dsimp [C]; omega)
            (by dsimp [r', p]; omega) (by dsimp [C]; omega))
      (by rw [muSubst_subpattern_two_apply, muSubst_subpattern_two_apply]
          exact mu_entry_congr hcol2 (by dsimp [r', p]; omega) (by dsimp [C]; omega)
            (by dsimp [r', p]; omega) (by dsimp [C]; omega))
    rw [muSubst_subpattern_two_apply, muSubst_subpattern_two_apply] at hright
    exact mu_entry_congr hright (by dsimp [r', p]; omega) (by dsimp [C]; omega)
      (by dsimp [r', p]; omega) (by dsimp [C]; omega)

/-- Right-extension cardinality identity `|P_{i,j}(T, m × n)| = |P_{i,j}(T, m × (n + 1))|` for
`i, j ∈ {1, 2}`, `m ≥ 1`, `n ≥ 2`, and `(j - 1 + n) % 2 = 1`. -/
theorem card_patternsPijT_eq_right_succ {i j m n : ℕ}
    (hi : i ∈ ({1, 2} : Finset ℕ)) (hj : j ∈ ({1, 2} : Finset ℕ))
    (hm : 1 ≤ m) (hn : 2 ≤ n) (hpar : (j - 1 + n) % 2 = 1) :
    (patternsPijT i j m n).card = (patternsPijT i j m (n + 1)).card :=
  card_eq_of_existsUnique_preimage
    (fun v ↦ v.subpattern1 1 1 m n (by decide) (by decide) (by omega) (by omega))
    (fun _ hv ↦ subpattern1_right_mem_patternsPijT hm (by omega) hv)
    (fun _ hu ↦ existsUnique_patternsPijT_right_ext hi hj hm hn hpar hu)

/-- Cardinality equality `|P_{2,1}(T, 3 × 3)| = |P_{1,1}(T, 4 × 4)|`. -/
theorem card_patternsPijT_two_one_three_eq_one_one_four :
    (patternsPijT 2 1 3 3).card = (patternsPijT 1 1 4 4).card := by
  rw [card_patternsPijT_two_eq_one_succ (by decide) (by decide) (by decide),
    card_patternsPijT_eq_right_succ (by decide) (by decide) (by decide) (by decide) (by decide)]

/-- Phase-count equality `a_{2,1}(3) = a_{1,1}(4)`. -/
theorem termA_two_one_three_eq_one_one_four : termA 2 1 3 = termA 1 1 4 := by
  rw [termA_def, termA_def, card_patternsPijT_two_one_three_eq_one_one_four]

/-- Every `3 × 3` pattern `u ∈ patternsPijT 2 1 3 3` extends uniquely to `v ∈ patternsPijT 1 1 4 4`
satisfying `v[2, 1, 3 × 3] = u`. -/
theorem existsUnique_patternsPijT_one_one_four_ext
    {u : Pattern LetterA 3 3} (hu : u ∈ patternsPijT 2 1 3 3) :
    ∃! v, v ∈ patternsPijT 1 1 4 4 ∧
      v.subpattern1 2 1 3 3 (by decide) (by decide) (by decide) (by decide) = u := by
  obtain ⟨w, ⟨hw_mem, hw_sub⟩, hw_uniq⟩ :=
    existsUnique_patternsPijT_top_ext (by decide) (by decide) (by decide) hu
  obtain ⟨v, ⟨hv_mem, hv_sub⟩, hv_uniq⟩ :=
    existsUnique_patternsPijT_right_ext (by decide) (by decide) (by decide) (by decide)
      (by decide) hw_mem
  have hcomp : ∀ y : Pattern LetterA 4 4,
      (y.subpattern1 1 1 4 3 (by decide) (by decide) (by decide) (by decide)).subpattern1
        2 1 3 3 (by decide) (by decide) (by decide) (by decide) =
        y.subpattern1 2 1 3 3 (by decide) (by decide) (by decide) (by decide) := fun y ↦ by
    rw [Pattern.subpattern1_def, Pattern.subpattern1_def, Pattern.subpattern1_def,
      Pattern.subpattern_subpattern]
  refine ⟨v, ⟨hv_mem, by rw [← hcomp v, hv_sub, hw_sub]⟩, fun v' ⟨hv'_mem, hv'_sub⟩ ↦ ?_⟩
  have hw'_mem := subpattern1_right_mem_patternsPijT (by decide) (by decide) hv'_mem
  exact hv_uniq _ ⟨hv'_mem, hw_uniq _ ⟨hw'_mem, (hcomp v').trans hv'_sub⟩⟩

/-- Equality `a_{1,2}(2n) = b_{1,2}(2n)` for `n ≥ 1`. -/
theorem termA_one_two_two_mul {n : ℕ} (hn : 1 ≤ n) : termA 1 2 (2 * n) = termB 1 2 (2 * n) := by
  rw [termA_def, termB_def]
  exact card_patternsPijT_eq_right_succ (by decide) (by decide) (by omega) (by omega) (by omega)

/-- Equality `b_{2,2}(2n - 1) = a_{1,2}(2n)` for `n ≥ 2`. -/
theorem termB_two_two_two_mul_sub_one {n : ℕ} (hn : 2 ≤ n) :
    termB 2 2 (2 * n - 1) = termA 1 2 (2 * n) := by
  rw [termB_def, termA_def, show 2 * n - 1 + 1 = 2 * n by omega]
  have h := card_patternsPijT_two_eq_one_succ (j := 2) (m := 2 * n - 1) (n := 2 * n)
    (by decide) (by omega) (by omega)
  rwa [show 2 * n - 1 + 1 = 2 * n by omega] at h

/-- Equality `a_{2,1}(2n) = c_{1,1}(2n)` for `n ≥ 1`. -/
theorem termA_two_one_two_mul {n : ℕ} (hn : 1 ≤ n) : termA 2 1 (2 * n) = termC 1 1 (2 * n) := by
  rw [termA_def, termC_def]
  exact card_patternsPijT_two_eq_one_succ (by decide) (by omega) (by omega)

/-- Equality `c_{2,1}(2n - 1) = a_{2,1}(2n)` for `n ≥ 2`. -/
theorem termC_two_one_two_mul_sub_one {n : ℕ} (hn : 2 ≤ n) :
    termC 2 1 (2 * n - 1) = termA 2 1 (2 * n) := by
  rw [termC_def, termA_def, show 2 * n - 1 + 1 = 2 * n by omega]
  have h := card_patternsPijT_eq_right_succ (i := 2) (j := 1) (m := 2 * n) (n := 2 * n - 1)
    (by decide) (by decide) (by omega) (by omega) (by omega)
  rwa [show 2 * n - 1 + 1 = 2 * n by omega] at h

/-- Equality `c_{1,2}(2n) = a_{2,2}(2n)` for `n ≥ 1`. -/
theorem termC_one_two_two_mul {n : ℕ} (hn : 1 ≤ n) : termC 1 2 (2 * n) = termA 2 2 (2 * n) := by
  rw [termC_def, termA_def]
  exact (card_patternsPijT_two_eq_one_succ (by decide) (by omega) (by omega)).symm

/-- Equality `a_{1,2}(2n + 1) = a_{2,2}(2n)` for `n ≥ 1`. -/
theorem termA_one_two_two_mul_add_one {n : ℕ} (hn : 1 ≤ n) :
    termA 1 2 (2 * n + 1) = termA 2 2 (2 * n) := by
  rw [← termC_one_two_two_mul hn, termA_def, termC_def]; symm
  exact card_patternsPijT_eq_right_succ (by decide) (by decide) (by omega) (by omega) (by omega)

/-- Equality `b_{2,2}(2n) = a_{2,2}(2n)` for `n ≥ 1`. -/
theorem termB_two_two_two_mul {n : ℕ} (hn : 1 ≤ n) : termB 2 2 (2 * n) = termA 2 2 (2 * n) := by
  rw [termB_def, termA_def]; symm
  exact card_patternsPijT_eq_right_succ (by decide) (by decide) (by omega) (by omega) (by omega)

/-- Equality `b_{1,1}(2n + 1) = a_{1,1}(2n + 1)` for `n ≥ 1`. -/
theorem termB_one_one_two_mul_add_one {n : ℕ} (hn : 1 ≤ n) :
    termB 1 1 (2 * n + 1) = termA 1 1 (2 * n + 1) := by
  rw [termB_def, termA_def]; symm
  exact card_patternsPijT_eq_right_succ (by decide) (by decide) (by omega) (by omega) (by omega)

/-- Equality `b_{2,1}(2n) = a_{1,1}(2n + 1)` for `n ≥ 1`. -/
theorem termB_two_one_two_mul {n : ℕ} (hn : 1 ≤ n) :
    termB 2 1 (2 * n) = termA 1 1 (2 * n + 1) := by
  rw [termB_def, termA_def]
  exact card_patternsPijT_two_eq_one_succ (by decide) (by omega) (by omega)

/-- Equality `c_{1,1}(2n + 1) = a_{2,1}(2n + 1)` for `n ≥ 1`. -/
theorem termC_one_one_two_mul_add_one {n : ℕ} (hn : 1 ≤ n) :
    termC 1 1 (2 * n + 1) = termA 2 1 (2 * n + 1) := by
  rw [termC_def, termA_def]
  exact (card_patternsPijT_two_eq_one_succ (by decide) (by omega) (by omega)).symm

/-- Equality `a_{1,1}(2n + 2) = a_{2,1}(2n + 1)` for `n ≥ 1`. -/
theorem termA_one_one_two_mul_add_two {n : ℕ} (hn : 1 ≤ n) :
    termA 1 1 (2 * n + 2) = termA 2 1 (2 * n + 1) := by
  rw [← termC_one_one_two_mul_add_one hn, termA_def, termC_def]; symm
  exact card_patternsPijT_eq_right_succ (by decide) (by decide) (by omega) (by omega) (by omega)

/-- Equality `b_{2,1}(2n + 1) = a_{2,1}(2n + 1)` for `n ≥ 1`. -/
theorem termB_two_one_two_mul_add_one {n : ℕ} (hn : 1 ≤ n) :
    termB 2 1 (2 * n + 1) = termA 2 1 (2 * n + 1) := by
  rw [termB_def, termA_def]; symm
  exact card_patternsPijT_eq_right_succ (by decide) (by decide) (by omega) (by omega) (by omega)

/-- Equality `c_{1,2}(2n + 1) = a_{2,2}(2n + 1)` for `n ≥ 1`. -/
theorem termC_one_two_two_mul_add_one {n : ℕ} (hn : 1 ≤ n) :
    termC 1 2 (2 * n + 1) = termA 2 2 (2 * n + 1) := by
  rw [termC_def, termA_def]
  exact (card_patternsPijT_two_eq_one_succ (by decide) (by omega) (by omega)).symm

/-- Equality `c_{2,2}(2n) = a_{2,2}(2n + 1)` for `n ≥ 1`. -/
theorem termC_two_two_two_mul {n : ℕ} (hn : 1 ≤ n) :
    termC 2 2 (2 * n) = termA 2 2 (2 * n + 1) := by
  rw [termC_def, termA_def]
  exact card_patternsPijT_eq_right_succ (by decide) (by decide) (by omega) (by omega) (by omega)

/-- Complete six-part system of even/odd `termA`, `termB`, and `termC` extension equalities for
`n ≥ 2`. -/
theorem first_abc_equalities {n : ℕ} (hn : 2 ≤ n) :
    (termA 1 2 (2 * n) = termB 1 2 (2 * n) ∧ termB 1 2 (2 * n) = termB 2 2 (2 * n - 1)) ∧
    (termA 2 1 (2 * n) = termC 1 1 (2 * n) ∧ termC 1 1 (2 * n) = termC 2 1 (2 * n - 1)) ∧
    (termA 2 2 (2 * n) = termA 1 2 (2 * n + 1) ∧ termA 1 2 (2 * n + 1) = termC 1 2 (2 * n) ∧
      termC 1 2 (2 * n) = termB 2 2 (2 * n)) ∧
    (termA 1 1 (2 * n + 1) = termB 1 1 (2 * n + 1) ∧ termB 1 1 (2 * n + 1) = termB 2 1 (2 * n)) ∧
    (termA 2 1 (2 * n + 1) = termA 1 1 (2 * n + 2) ∧
      termA 1 1 (2 * n + 2) = termB 2 1 (2 * n + 1) ∧
      termB 2 1 (2 * n + 1) = termC 1 1 (2 * n + 1)) ∧
    (termA 2 2 (2 * n + 1) = termC 1 2 (2 * n + 1) ∧
      termC 1 2 (2 * n + 1) = termC 2 2 (2 * n)) := by
  have hn1 : 1 ≤ n := by omega
  refine ⟨⟨termA_one_two_two_mul hn1, by
      rw [← termA_one_two_two_mul hn1, termB_two_two_two_mul_sub_one hn]⟩,
    ⟨termA_two_one_two_mul hn1, by
      rw [← termA_two_one_two_mul hn1, termC_two_one_two_mul_sub_one hn]⟩,
    ⟨(termA_one_two_two_mul_add_one hn1).symm,
      by rw [termA_one_two_two_mul_add_one hn1, termC_one_two_two_mul hn1],
      by rw [termC_one_two_two_mul hn1, termB_two_two_two_mul hn1]⟩,
    ⟨(termB_one_one_two_mul_add_one hn1).symm,
      by rw [termB_one_one_two_mul_add_one hn1, termB_two_one_two_mul hn1]⟩,
    ⟨(termA_one_one_two_mul_add_two hn1).symm,
      by rw [termA_one_one_two_mul_add_two hn1, termB_two_one_two_mul_add_one hn1],
      by rw [termB_two_one_two_mul_add_one hn1, termC_one_one_two_mul_add_one hn1]⟩,
    ⟨(termC_one_two_two_mul_add_one hn1).symm,
      by rw [termC_one_two_two_mul_add_one hn1, termC_two_two_two_mul hn1]⟩⟩

/-- Complete twelve-part mod-4 system of `termA`, `termB`, and `termC` equalities for `n ≥ 1`,
derived from `first_abc_equalities` at `2 * n` and `2 * n + 1`. -/
theorem abc_equalities_four_mul {n : ℕ} (hn : 1 ≤ n) :
    termA 1 2 (4 * n) = termB 1 2 (4 * n) ∧ termA 2 1 (4 * n) = termC 1 1 (4 * n) ∧
    (termA 2 2 (4 * n) = termA 1 2 (4 * n + 1) ∧ termA 1 2 (4 * n + 1) = termC 1 2 (4 * n) ∧
      termC 1 2 (4 * n) = termB 2 2 (4 * n)) ∧
    (termA 1 1 (4 * n + 1) = termB 1 1 (4 * n + 1) ∧ termB 1 1 (4 * n + 1) = termB 2 1 (4 * n)) ∧
    (termA 2 1 (4 * n + 1) = termA 1 1 (4 * n + 2) ∧
      termA 1 1 (4 * n + 2) = termC 1 1 (4 * n + 1) ∧
      termC 1 1 (4 * n + 1) = termB 2 1 (4 * n + 1)) ∧
    (termA 2 2 (4 * n + 1) = termC 1 2 (4 * n + 1) ∧ termC 1 2 (4 * n + 1) = termC 2 2 (4 * n)) ∧
    (termA 1 2 (4 * n + 2) = termB 1 2 (4 * n + 2) ∧
      termB 1 2 (4 * n + 2) = termB 2 2 (4 * n + 1)) ∧
    (termA 2 1 (4 * n + 2) = termC 1 1 (4 * n + 2) ∧
      termC 1 1 (4 * n + 2) = termC 2 1 (4 * n + 1)) ∧
    (termA 2 2 (4 * n + 2) = termA 1 2 (4 * n + 3) ∧
      termA 1 2 (4 * n + 3) = termC 1 2 (4 * n + 2) ∧
      termC 1 2 (4 * n + 2) = termB 2 2 (4 * n + 2)) ∧
    (termA 1 1 (4 * n + 3) = termB 1 1 (4 * n + 3) ∧
      termB 1 1 (4 * n + 3) = termB 2 1 (4 * n + 2)) ∧
    (termA 2 1 (4 * n + 3) = termC 1 1 (4 * n + 3) ∧
      termC 1 1 (4 * n + 3) = termB 2 1 (4 * n + 3)) ∧
    (termA 2 2 (4 * n + 3) = termC 1 2 (4 * n + 3) ∧
      termC 1 2 (4 * n + 3) = termC 2 2 (4 * n + 2)) := by
  have heven := first_abc_equalities (n := 2 * n) (by omega)
  have hodd := first_abc_equalities (n := 2 * n + 1) (by omega)
  rw [show 2 * (2 * n) = 4 * n by omega] at heven
  rw [show 2 * (2 * n + 1) - 1 = 4 * n + 1 by omega,
    show 2 * (2 * n + 1) + 1 = 4 * n + 3 by omega, show 2 * (2 * n + 1) + 2 = 4 * n + 4 by omega,
    show 2 * (2 * n + 1) = 4 * n + 2 by omega] at hodd
  obtain ⟨⟨h1a, _⟩, ⟨h2a, _⟩, h3, h4, ⟨h5a, h5b, h5c⟩, h6⟩ := heven
  obtain ⟨h7, h8, h9, h10, ⟨h11a, h11b, h11c⟩, h12⟩ := hodd
  exact ⟨h1a, h2a, h3, h4, ⟨h5a, h5b.trans h5c, h5c.symm⟩, h6,
    h7, h8, h9, h10, ⟨h11a.trans (h11b.trans h11c), h11c.symm⟩, h12⟩

/-! ### 3. Local `Q`-Determination on `mu2Subst` and Level-2 `Q`-Extension Bijection -/

private theorem mu2Subst_subpattern_two_apply {R C : ℕ} (X : Pattern LetterA R C)
    (p q : ℕ) (hp : p + 2 ≤ R) (hq : q + 2 ≤ C) (r c : Fin 8) :
    mu2Subst (X.subpattern p q 2 2 hp hq) r c =
      mu2Subst X ⟨4 * p + r.1, by omega⟩ ⟨4 * q + c.1, by omega⟩ := by
  simp only [mu2Subst_apply, Pattern.subpattern_apply]
  rw [show (⟨(4 * p + r.1) / 4, by omega⟩ : Fin R) = ⟨p + r.1 / 4, by omega⟩ from
      Fin.ext (by dsimp only; omega),
    show (⟨(4 * q + c.1) / 4, by omega⟩ : Fin C) = ⟨q + c.1 / 4, by omega⟩ from
      Fin.ext (by dsimp only; omega),
    show (⟨(4 * p + r.1) % 4, by omega⟩ : Fin 4) = ⟨r.1 % 4, by omega⟩ from
      Fin.ext (by dsimp only; omega),
    show (⟨(4 * q + c.1) % 4, by omega⟩ : Fin 4) = ⟨c.1 % 4, by omega⟩ from
      Fin.ext (by dsimp only; omega)]

private theorem mu2_slice_eq {R C : ℕ} {X₁ X₂ : Pattern LetterA R C}
    {p q : ℕ} {hp : p + 2 ≤ R} {hq : q + 2 ≤ C} {r c : Fin 8}
    (h : mu2Subst X₁ ⟨4 * p + r.1, by omega⟩ ⟨4 * q + c.1, by omega⟩ =
      mu2Subst X₂ ⟨4 * p + r.1, by omega⟩ ⟨4 * q + c.1, by omega⟩) :
    mu2Subst (X₁.subpattern p q 2 2 hp hq) r c =
      mu2Subst (X₂.subpattern p q 2 2 hp hq) r c := by
  rwa [mu2Subst_subpattern_two_apply, mu2Subst_subpattern_two_apply]

private theorem mu2_of_slice_eq {R C : ℕ} {X₁ X₂ : Pattern LetterA R C}
    {p q : ℕ} {hp : p + 2 ≤ R} {hq : q + 2 ≤ C} {r c : Fin 8}
    {R₀ C₀ : ℕ} {hR₀ : R₀ < 4 * R} {hC₀ : C₀ < 4 * C}
    (hr : R₀ = 4 * p + r.1) (hc : C₀ = 4 * q + c.1)
    (h : mu2Subst (X₁.subpattern p q 2 2 hp hq) r c =
      mu2Subst (X₂.subpattern p q 2 2 hp hq) r c) :
    mu2Subst X₁ ⟨R₀, hR₀⟩ ⟨C₀, hC₀⟩ = mu2Subst X₂ ⟨R₀, hR₀⟩ ⟨C₀, hC₀⟩ := by
  rw [mu2Subst_subpattern_two_apply, mu2Subst_subpattern_two_apply] at h
  rwa [show (⟨R₀, hR₀⟩ : Fin (4 * R)) = ⟨4 * p + r.1, by omega⟩ from Fin.ext hr,
    show (⟨C₀, hC₀⟩ : Fin (4 * C)) = ⟨4 * q + c.1, by omega⟩ from Fin.ext hc]

private def qLeftTbl : List (ℕ × ℕ) := [(1293, 133), (1421, 133), (7188, 156), (7316, 156),
  (25466, 227), (25594, 227), (27234, 234), (27235, 251), (27362, 234), (27363, 251),
  (29291, 242), (29419, 242), (31602, 234), (31603, 251), (31730, 234), (31731, 251),
  (34061, 5), (34189, 5), (39956, 28), (40084, 28), (58234, 99), (58362, 99), (60002, 106),
  (60003, 123), (60130, 106), (60131, 123), (62059, 114), (62187, 114), (64370, 106),
  (64371, 123), (64498, 106), (64499, 123)]

private def qRightTbl : List (ℕ × ℕ) := [(208, 3461), (216, 3333), (321, 1180), (329, 1052),
  (1574, 746), (1582, 618), (1591, 746), (1599, 618), (1719, 3058), (1727, 2930), (1830, 1019),
  (1838, 891), (1847, 1019), (1855, 891), (1958, 2787), (1966, 2659), (2256, 3461),
  (2264, 3333), (2369, 1180), (2377, 1052), (3622, 746), (3630, 618), (3639, 746), (3647, 618),
  (3767, 3058), (3775, 2930), (3878, 1019), (3886, 891), (3895, 1019), (3903, 891),
  (4006, 2787), (4014, 2659)]

private def qTopTbl : List (ℕ × ℕ) := [(602, 3125), (603, 3125), (858, 3109), (859, 3109),
  (1542, 368), (1543, 368), (1550, 2552), (1551, 2552), (1798, 352), (1799, 352), (1806, 2536),
  (1807, 2536), (2770, 1213), (2771, 1213), (3026, 1197), (3027, 1197), (3718, 368),
  (3719, 368), (3726, 2552), (3727, 2552), (3974, 352), (3975, 352), (3982, 2536), (3983, 2536)]

private def qBotTbl : List (ℕ × ℕ) := [(2507174, 4833240), (2507191, 4828888),
  (3033518, 4306896), (3033535, 4302544), (3621286, 4833240), (3621303, 4828888),
  (4147630, 4306896), (4147647, 4302544), (6427770, 9759629), (6493291, 1341965),
  (6493306, 1338125), (6954083, 10285701), (6954098, 10281861), (7476331, 1341965),
  (7476346, 1338125), (7541882, 9759629), (8068195, 10285701), (8068210, 10281861),
  (14849274, 1338125), (14914795, 9763469), (14914810, 9759629), (15375587, 1864197),
  (15375602, 1860357), (15897835, 9763469), (15897850, 9759629), (15963386, 1338125),
  (16489699, 1864197), (16489714, 1860357)]

private def qBotPairs : List (Fin 8 × Fin 8) := [(1, 2), (2, 3), (3, 4), (5, 6), (6, 7)]

private theorem checkQLeftTbl_eq : (codesT5.all fun k ↦ let g := mu2Subst (decodeA2x2 k)
    (List.finRange 8).all fun r ↦ lookupNat qLeftTbl (pack4 (g r 3) (g r 4) (g r 5) (g r 6)) ==
      pack2 (g r 1) (g r 2)) = true := by decide

private theorem checkQRightTbl_eq : (codesT5.all fun k ↦ let g := mu2Subst (decodeA2x2 k)
    (List.finRange 8).all fun r ↦ lookupNat qRightTbl (pack3 (g r 2) (g r 3) (g r 4)) ==
      pack3 (g r 5) (g r 6) (g r 7)) = true := by decide

private theorem checkQTopTbl_eq : (codesT5.all fun k ↦ let g := mu2Subst (decodeA2x2 k)
    (List.finRange 8).all fun c ↦ lookupNat qTopTbl (pack3 (g 3 c) (g 4 c) (g 5 c)) ==
      pack3 (g 0 c) (g 1 c) (g 2 c)) = true := by decide

private theorem checkQBotTbl_eq : (codesT5.all fun k ↦ let g := mu2Subst (decodeA2x2 k)
    qBotPairs.all fun ⟨c₀, c₁⟩ ↦
      lookupNat qBotTbl (pack6 (g 1 c₀) (g 1 c₁) (g 2 c₀) (g 2 c₁) (g 3 c₀) (g 3 c₁)) ==
        pack6 (g 4 c₀) (g 4 c₁) (g 5 c₀) (g 5 c₁) (g 6 c₀) (g 6 c₁)) = true := by decide

private theorem mu2Subst_left_eq_of_two_two {y₁ y₂ : Pattern LetterA 2 2}
    (hy₁ : y₁ ∈ patternsInfT 2 2) (hy₂ : y₂ ∈ patternsInfT 2 2) (r : Fin 8)
    (h3 : mu2Subst y₁ r 3 = mu2Subst y₂ r 3) (h4 : mu2Subst y₁ r 4 = mu2Subst y₂ r 4)
    (h5 : mu2Subst y₁ r 5 = mu2Subst y₂ r 5) (h6 : mu2Subst y₁ r 6 = mu2Subst y₂ r 6) :
    mu2Subst y₁ r 1 = mu2Subst y₂ r 1 ∧ mu2Subst y₁ r 2 = mu2Subst y₂ r 2 := by
  have hr₁ := List.all_eq_true.mp (eval_codesT5 checkQLeftTbl_eq hy₁) r (List.mem_finRange r)
  have hr₂ := List.all_eq_true.mp (eval_codesT5 checkQLeftTbl_eq hy₂) r (List.mem_finRange r)
  simp only [decodeA2x2_encodeA2x2, beq_iff_eq] at hr₁ hr₂
  exact pack2_inj (by rw [← hr₁, ← hr₂, h3, h4, h5, h6])

private theorem mu2Subst_right_eq_of_two_two {y₁ y₂ : Pattern LetterA 2 2}
    (hy₁ : y₁ ∈ patternsInfT 2 2) (hy₂ : y₂ ∈ patternsInfT 2 2) (r : Fin 8)
    (h2 : mu2Subst y₁ r 2 = mu2Subst y₂ r 2) (h3 : mu2Subst y₁ r 3 = mu2Subst y₂ r 3)
    (h4 : mu2Subst y₁ r 4 = mu2Subst y₂ r 4) :
    mu2Subst y₁ r 5 = mu2Subst y₂ r 5 ∧ mu2Subst y₁ r 6 = mu2Subst y₂ r 6 ∧
      mu2Subst y₁ r 7 = mu2Subst y₂ r 7 := by
  have hr₁ := List.all_eq_true.mp (eval_codesT5 checkQRightTbl_eq hy₁) r (List.mem_finRange r)
  have hr₂ := List.all_eq_true.mp (eval_codesT5 checkQRightTbl_eq hy₂) r (List.mem_finRange r)
  simp only [decodeA2x2_encodeA2x2, beq_iff_eq] at hr₁ hr₂
  exact pack3_inj (by rw [← hr₁, ← hr₂, h2, h3, h4])

private theorem mu2Subst_top_eq_of_two_two {y₁ y₂ : Pattern LetterA 2 2}
    (hy₁ : y₁ ∈ patternsInfT 2 2) (hy₂ : y₂ ∈ patternsInfT 2 2) (c : Fin 8)
    (h3 : mu2Subst y₁ 3 c = mu2Subst y₂ 3 c) (h4 : mu2Subst y₁ 4 c = mu2Subst y₂ 4 c)
    (h5 : mu2Subst y₁ 5 c = mu2Subst y₂ 5 c) :
    mu2Subst y₁ 0 c = mu2Subst y₂ 0 c ∧ mu2Subst y₁ 1 c = mu2Subst y₂ 1 c ∧
      mu2Subst y₁ 2 c = mu2Subst y₂ 2 c := by
  have hc₁ := List.all_eq_true.mp (eval_codesT5 checkQTopTbl_eq hy₁) c (List.mem_finRange c)
  have hc₂ := List.all_eq_true.mp (eval_codesT5 checkQTopTbl_eq hy₂) c (List.mem_finRange c)
  simp only [decodeA2x2_encodeA2x2, beq_iff_eq] at hc₁ hc₂
  exact pack3_inj (by rw [← hc₁, ← hc₂, h3, h4, h5])

private theorem mu2Subst_bot_eq_of_two_two {y₁ y₂ : Pattern LetterA 2 2}
    (hy₁ : y₁ ∈ patternsInfT 2 2) (hy₂ : y₂ ∈ patternsInfT 2 2)
    {c₀ c₁ : Fin 8} (hpair : (c₀, c₁) ∈ qBotPairs)
    (h10 : mu2Subst y₁ 1 c₀ = mu2Subst y₂ 1 c₀) (h11 : mu2Subst y₁ 1 c₁ = mu2Subst y₂ 1 c₁)
    (h20 : mu2Subst y₁ 2 c₀ = mu2Subst y₂ 2 c₀) (h21 : mu2Subst y₁ 2 c₁ = mu2Subst y₂ 2 c₁)
    (h30 : mu2Subst y₁ 3 c₀ = mu2Subst y₂ 3 c₀) (h31 : mu2Subst y₁ 3 c₁ = mu2Subst y₂ 3 c₁) :
    mu2Subst y₁ 4 c₀ = mu2Subst y₂ 4 c₀ ∧ mu2Subst y₁ 4 c₁ = mu2Subst y₂ 4 c₁ ∧
      mu2Subst y₁ 5 c₀ = mu2Subst y₂ 5 c₀ ∧ mu2Subst y₁ 5 c₁ = mu2Subst y₂ 5 c₁ ∧
      mu2Subst y₁ 6 c₀ = mu2Subst y₂ 6 c₀ ∧ mu2Subst y₁ 6 c₁ = mu2Subst y₂ 6 c₁ := by
  have hc₁ := List.all_eq_true.mp (eval_codesT5 checkQBotTbl_eq hy₁) _ hpair
  have hc₂ := List.all_eq_true.mp (eval_codesT5 checkQBotTbl_eq hy₂) _ hpair
  simp only [decodeA2x2_encodeA2x2, beq_iff_eq] at hc₁ hc₂
  exact pack6_inj (by rw [← hc₁, ← hc₂, h10, h11, h20, h21, h30, h31])

private theorem exists_qBot_col {n c : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c ∧ c ≤ 4 * n + 7) :
    ∃ (q : ℕ) (_ : q + 2 ≤ n + 2) (c₀ c₁ : Fin 8), (c₀, c₁) ∈ qBotPairs ∧
      (1 ≤ 4 * q + c₀.1 ∧ 4 * q + c₀.1 ≤ 4 * n + 7) ∧
      (1 ≤ 4 * q + c₁.1 ∧ 4 * q + c₁.1 ≤ 4 * n + 7) ∧
      (c = 4 * q + c₀.1 ∨ c = 4 * q + c₁.1) := by
  by_cases hle : c ≤ 4 * n + 4
  · have hq : (c - 1) / 4 + 2 ≤ n + 2 := by omega
    rcases (by omega : c - 4 * ((c - 1) / 4) = 1 ∨ c - 4 * ((c - 1) / 4) = 2 ∨
        c - 4 * ((c - 1) / 4) = 3 ∨ c - 4 * ((c - 1) / 4) = 4) with h | h | h | h
    · exact ⟨_, hq, 1, 2, by decide, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        Or.inl (by dsimp; omega)⟩
    · exact ⟨_, hq, 2, 3, by decide, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        Or.inl (by dsimp; omega)⟩
    · exact ⟨_, hq, 3, 4, by decide, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        Or.inl (by dsimp; omega)⟩
    · exact ⟨_, hq, 3, 4, by decide, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        Or.inr (by dsimp; omega)⟩
  · rcases (by omega : c = 4 * n + 5 ∨ c = 4 * n + 6 ∨ c = 4 * n + 7) with rfl | rfl | rfl
    · exact ⟨n, le_refl _, 5, 6, by decide, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, Or.inl rfl⟩
    · exact ⟨n, le_refl _, 6, 7, by decide, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, Or.inl rfl⟩
    · exact ⟨n, le_refl _, 6, 7, by decide, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, Or.inr rfl⟩

private theorem mu2Subst_ext_window {n : ℕ} (hn : 1 ≤ n)
    {x₁ x₂ : Pattern LetterA (n + 2) (n + 2)}
    (hx₁ : x₁ ∈ patternsInfT (n + 2) (n + 2)) (hx₂ : x₂ ∈ patternsInfT (n + 2) (n + 2))
    (hmid : (mu2Subst x₁).subpattern 3 3 (4 * n + 1) (4 * n + 2) (by omega) (by omega) =
      (mu2Subst x₂).subpattern 3 3 (4 * n + 1) (4 * n + 2) (by omega) (by omega)) :
    (mu2Subst x₁).subpattern 0 1 (4 * n + 7) (4 * n + 7) (by omega) (by omega) =
      (mu2Subst x₂).subpattern 0 1 (4 * n + 7) (4 * n + 7) (by omega) (by omega) := by
  have hcell : ∀ {r c : ℕ} (hr : 3 ≤ r ∧ r ≤ 4 * n + 3) (hc : 3 ≤ c ∧ c ≤ 4 * n + 4),
      mu2Subst x₁ ⟨r, by omega⟩ ⟨c, by omega⟩ = mu2Subst x₂ ⟨r, by omega⟩ ⟨c, by omega⟩ := by
    intro r c hr hc
    have h := congr_fun₂ (congr_arg Pattern.entry hmid) ⟨r - 3, by omega⟩ ⟨c - 3, by omega⟩
    simp only [Pattern.subpattern_apply] at h
    rwa [show (⟨r, by omega⟩ : Fin (4 * (n + 2))) = ⟨3 + (r - 3), by omega⟩ from
        Fin.ext (by dsimp only; omega),
      show (⟨c, by omega⟩ : Fin (4 * (n + 2))) = ⟨3 + (c - 3), by omega⟩ from
        Fin.ext (by dsimp only; omega)]
  have hwide : ∀ {r c : ℕ} (hr : 3 ≤ r ∧ r ≤ 4 * n + 3) (hc : 1 ≤ c ∧ c ≤ 4 * n + 7),
      mu2Subst x₁ ⟨r, by omega⟩ ⟨c, by omega⟩ = mu2Subst x₂ ⟨r, by omega⟩ ⟨c, by omega⟩ := by
    intro r c hr hc
    by_cases hc_mid : 3 ≤ c ∧ c ≤ 4 * n + 4
    · exact hcell hr hc_mid
    · have hp : r / 4 + 2 ≤ n + 2 := by omega
      let r' : Fin 8 := ⟨r % 4, by omega⟩
      have hr_eq : 4 * (r / 4) + r'.1 = r := by dsimp [r']; omega
      by_cases hc_left : c < 3
      · have hl := mu2Subst_left_eq_of_two_two (slice2x2_mem hx₁ (r / 4) 0 hp (by omega))
          (slice2x2_mem hx₂ (r / 4) 0 hp (by omega)) r'
          (mu2_slice_eq (hcell ⟨by omega, by omega⟩ ⟨by omega, by omega⟩))
          (mu2_slice_eq (hcell ⟨by omega, by omega⟩ ⟨by omega, by omega⟩))
          (mu2_slice_eq (hcell ⟨by omega, by omega⟩ ⟨by omega, by omega⟩))
          (mu2_slice_eq (hcell ⟨by omega, by omega⟩ ⟨by omega, by omega⟩))
        rcases (by omega : c = 1 ∨ c = 2) with rfl | rfl
        · exact mu2_of_slice_eq hr_eq.symm rfl hl.1
        · exact mu2_of_slice_eq hr_eq.symm rfl hl.2
      · have hrg := mu2Subst_right_eq_of_two_two (slice2x2_mem hx₁ (r / 4) n hp (by omega))
          (slice2x2_mem hx₂ (r / 4) n hp (by omega)) r'
          (mu2_slice_eq (hcell ⟨by omega, by omega⟩ ⟨by omega, by omega⟩))
          (mu2_slice_eq (hcell ⟨by omega, by omega⟩ ⟨by omega, by omega⟩))
          (mu2_slice_eq (hcell ⟨by omega, by omega⟩ ⟨by omega, by omega⟩))
        rcases (by omega : c = 4 * n + 5 ∨ c = 4 * n + 6 ∨ c = 4 * n + 7) with rfl | rfl | rfl
        · exact mu2_of_slice_eq hr_eq.symm rfl hrg.1
        · exact mu2_of_slice_eq hr_eq.symm rfl hrg.2.1
        · exact mu2_of_slice_eq hr_eq.symm rfl hrg.2.2
  ext i j; simp only [Pattern.subpattern_apply, Nat.zero_add]
  have hi_le : i.1 ≤ 4 * n + 6 := by have := i.2; omega
  have hj_bnd : 1 ≤ 1 + j.1 ∧ 1 + j.1 ≤ 4 * n + 7 := by have := j.2; omega
  by_cases hr_mid : 3 ≤ i.1 ∧ i.1 ≤ 4 * n + 3
  · exact hwide hr_mid hj_bnd
  · by_cases hr_top : i.1 < 3
    · let q := min ((1 + j.1) / 4) n; have hq : q + 2 ≤ n + 2 := by dsimp [q]; omega
      let c' : Fin 8 := ⟨1 + j.1 - 4 * q, by dsimp [q]; omega⟩
      have hc_eq : 1 + j.1 = 4 * q + c'.1 := by dsimp [c', q]; omega
      have htp := mu2Subst_top_eq_of_two_two (slice2x2_mem hx₁ 0 q (by omega) hq)
        (slice2x2_mem hx₂ 0 q (by omega) hq) c'
        (mu2_slice_eq (hwide ⟨by omega, by omega⟩ ⟨by omega, by omega⟩))
        (mu2_slice_eq (hwide ⟨by omega, by omega⟩ ⟨by omega, by omega⟩))
        (mu2_slice_eq (hwide ⟨by omega, by omega⟩ ⟨by omega, by omega⟩))
      rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with hi0 | hi1 | hi2
      · exact mu2_of_slice_eq hi0 hc_eq htp.1
      · exact mu2_of_slice_eq hi1 hc_eq htp.2.1
      · exact mu2_of_slice_eq hi2 hc_eq htp.2.2
    · obtain ⟨q, hq, c₀, c₁, hpair, hc₀_bnd, hc₁_bnd, hc_cases⟩ := exists_qBot_col hn hj_bnd
      have hbt := mu2Subst_bot_eq_of_two_two (slice2x2_mem hx₁ n q (by omega) hq)
        (slice2x2_mem hx₂ n q (by omega) hq) hpair
        (mu2_slice_eq (hwide ⟨by omega, by omega⟩ hc₀_bnd))
        (mu2_slice_eq (hwide ⟨by omega, by omega⟩ hc₁_bnd))
        (mu2_slice_eq (hwide ⟨by omega, by omega⟩ hc₀_bnd))
        (mu2_slice_eq (hwide ⟨by omega, by omega⟩ hc₁_bnd))
        (mu2_slice_eq (hwide ⟨by omega, by omega⟩ hc₀_bnd))
        (mu2_slice_eq (hwide ⟨by omega, by omega⟩ hc₁_bnd))
      rcases (by omega : i.1 = 4 * n + 4 ∨ i.1 = 4 * n + 5 ∨ i.1 = 4 * n + 6) with
          hi4 | hi5 | hi6 <;> rcases hc_cases with hc_eq | hc_eq
      · exact mu2_of_slice_eq hi4 hc_eq hbt.1
      · exact mu2_of_slice_eq hi4 hc_eq hbt.2.1
      · exact mu2_of_slice_eq hi5 hc_eq hbt.2.2.1
      · exact mu2_of_slice_eq hi5 hc_eq hbt.2.2.2.1
      · exact mu2_of_slice_eq hi6 hc_eq hbt.2.2.2.2.1
      · exact mu2_of_slice_eq hi6 hc_eq hbt.2.2.2.2.2

private theorem subpattern1_mem_patternsQijT_four_four {n : ℕ}
    {v : Pattern LetterA (4 * n + 7) (4 * n + 7)}
    (hv : v ∈ patternsQijT 1 2 (4 * n + 7) (4 * n + 7)) :
    v.subpattern1 4 3 (4 * n + 1) (4 * n + 2) (by decide) (by decide) (by omega) (by omega) ∈
      patternsQijT 4 4 (4 * n + 1) (4 * n + 2) := by
  rw [patternsQijT_eq_image_of_le (m' := n + 2) (n' := n + 2)
    (by omega) (by omega) (by omega) (by omega), Finset.mem_image] at hv
  obtain ⟨x, hx, rfl⟩ := hv
  rw [patternsQijT_eq_image_of_le (m' := n + 2) (n' := n + 2)
    (by omega) (by omega) (by omega) (by omega), Finset.mem_image]
  exact ⟨x, hx, by rw [Pattern.subpattern1_def, Pattern.subpattern_subpattern]⟩

/-- For every `n ≥ 1`, any pattern `u ∈ patternsQijT 4 4 (4 * n + 1) (4 * n + 2)` extends
uniquely on all four sides to `v ∈ patternsQijT 1 2 (4 * n + 7) (4 * n + 7)` satisfying
`v[4, 3, (4 * n + 1) × (4 * n + 2)] = u`. -/
theorem existsUnique_patternsQijT_ext {n : ℕ} (hn : 1 ≤ n)
    {u : Pattern LetterA (4 * n + 1) (4 * n + 2)}
    (hu : u ∈ patternsQijT 4 4 (4 * n + 1) (4 * n + 2)) :
    ∃! v, v ∈ patternsQijT 1 2 (4 * n + 7) (4 * n + 7) ∧
      v.subpattern1 4 3 (4 * n + 1) (4 * n + 2) (by decide) (by decide) (by omega) (by omega) =
        u := by
  have h1 := patternsQijT_eq_image_of_le (i := 1) (j := 2) (m := 4 * n + 7) (n := 4 * n + 7)
    (m' := n + 2) (n' := n + 2) (by omega) (by omega) (by omega) (by omega)
  have h2 := patternsQijT_eq_image_of_le (i := 4) (j := 4) (m := 4 * n + 1) (n := 4 * n + 2)
    (m' := n + 2) (n' := n + 2) (by omega) (by omega) (by omega) (by omega)
  rw [h2, Finset.mem_image] at hu; obtain ⟨x, hx, rfl⟩ := hu
  refine ⟨(mu2Subst x).subpattern 0 1 (4 * n + 7) (4 * n + 7) (by omega) (by omega),
    ⟨by rw [h1, Finset.mem_image]; exact ⟨x, hx, rfl⟩,
      by rw [Pattern.subpattern1_def, Pattern.subpattern_subpattern]⟩, ?_⟩
  rintro v' ⟨hv'_mem, hv'_sub⟩
  rw [h1, Finset.mem_image] at hv'_mem; obtain ⟨x', hx', rfl⟩ := hv'_mem
  rw [Pattern.subpattern1_def, Pattern.subpattern_subpattern] at hv'_sub
  exact mu2Subst_ext_window hn hx' hx hv'_sub

/-- Level-2 extension cardinality identity
`|Q_{4,4}(T, (4n + 1) × (4n + 2))| = |Q_{1,2}(T, (4n + 7) × (4n + 7))|` for `n ≥ 1`. -/
theorem card_patternsQijT_four_four_eq_one_two {n : ℕ} (hn : 1 ≤ n) :
    (patternsQijT 4 4 (4 * n + 1) (4 * n + 2)).card =
      (patternsQijT 1 2 (4 * n + 7) (4 * n + 7)).card :=
  card_eq_of_existsUnique_preimage
    (fun v ↦ v.subpattern1 4 3 (4 * n + 1) (4 * n + 2)
      (by decide) (by decide) (by omega) (by omega))
    (fun _ hv ↦ subpattern1_mem_patternsQijT_four_four hv)
    (fun _ hu ↦ existsUnique_patternsQijT_ext hn hu)

/-- Every `5 × 6` pattern `u ∈ patternsQijT 4 4 5 6` extends uniquely to
`v ∈ patternsQijT 1 2 11 11` satisfying `v[4, 3, 5 × 6] = u`. -/
theorem existsUnique_patternsQijT_eleven_ext
    {u : Pattern LetterA 5 6} (hu : u ∈ patternsQijT 4 4 5 6) :
    ∃! v, v ∈ patternsQijT 1 2 11 11 ∧
      v.subpattern1 4 3 5 6 (by decide) (by decide) (by decide) (by decide) = u :=
  existsUnique_patternsQijT_ext (n := 1) (by decide) hu

/-- Cardinality equality `|Q_{4,4}(T, 5 × 6)| = |Q_{1,2}(T, 11 × 11)|`. -/
theorem card_patternsQijT_five_six_eq_eleven :
    (patternsQijT 4 4 5 6).card = (patternsQijT 1 2 11 11).card :=
  card_patternsQijT_four_four_eq_one_two (n := 1) (by decide)

end Papers.arxiv_2409_03068
