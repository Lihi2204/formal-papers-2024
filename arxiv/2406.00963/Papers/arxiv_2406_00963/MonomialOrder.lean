module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Skandera, Daniel Soskin, "Permanental
   Inequalities for Totally Positive Matrices", arXiv:2406.00963,
   https://arxiv.org/abs/2406.00963v2, DOI: https://doi.org/10.37236/13098. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00963.BruhatOrder
public import Papers.arxiv_2406_00963.DoubleCosets

import PaperLib.GroupTheory.Perm.Bruhat
import TauCeti.GroupTheory.Coxeter.ChainProperty

/-!
# Total Nonnegativity Order on Monomials, Minor-Monomial Sums, and Worked Examples

Formalizes graded Bruhat covering chains in `Equiv.Perm (Fin r)`, Theorem 2.6 (four-way
characterization of totally nonnegative monomial differences in a multigraded component `𝒜_{M, O}`
via cumulative prefix sums `C^* ≥ D^*`, strong Bruhat order `w(C) ≤ w(D)` on minimal double-coset
representatives, and sums of `2 × 2` minor-monomial products), the unconditional global
characterization of totally nonnegative monomial differences across `ℤ[x]`, the order
anti-isomorphism `ExpMatrixWithMarginals M O ≃o (MODoubleCosetQuotient M O)ᵒᵈ`, and the worked
`n = 3, r = 4` example on `𝒜_{1123, 1222}` together with the formalization note on the displayed
minor decomposition in `arXiv:2406.00963` (`arXiv:2406.00963v2`).

## Main declarations

* Graded Bruhat covering chains: `exists_bruhatCoverChain`
* Minor-monomial products & single-step factorization: `IsMinorMonomialProduct`,
  `IsMinorMonomialProduct.isTotallyNonnegPoly`, `expMonomial_sub_mem_multigradedComponent`,
  `permMonomial_sub_mul_swap_eq_zero`, `isMinorMonomialProduct_permMonomial_sub_mul_swap`,
  `permMonomial_sub_mul_swap_eq_zero_or_isMinorMonomialProduct`
* Theorem 2.6 & global monomial order: `isTotallyNonnegPoly_expMonomial_sub_tfae`,
  `isTotallyNonnegPoly_expMonomial_sub_iff_prefixSum_ge`,
  `isTotallyNonnegPoly_expMonomial_sub_iff_bruhatLE`,
  `isTotallyNonnegPoly_expMonomial_sub_iff_sum_minorMonomialProduct`,
  `isTotallyNonnegPoly_expMonomial_sub_iff_global`
* Multigraded poset structure & dual double-coset isomorphism:
  `instPartialOrderExpMatrixWithMarginals`, `expMatrixWithMarginalsOrderEmbedding`,
  `expMatrixWithMarginalsOrderIsoDoubleCosetDual`
* Worked `𝒜_{1123, 1222}` example & Erratum 2: `exampleExpMatrix1`, `exampleExpMatrix2`,
  `exampleExpMatrix3`, `examplePerm2134`, `examplePerm2314`, `examplePerm2341`,
  `permOfExpMatrix_exampleExpMatrix1`, `permOfExpMatrix_exampleExpMatrix2`,
  `permOfExpMatrix_exampleExpMatrix3`, `prefixSum_exampleExpMatrix_chain_le`,
  `examplePerm_bruhatLT_chain`, `example1123_monomialTNNLE_chain`,
  `permMonomial_example1123_one_sub_2134`, `permMonomial_example1123_one_sub_2314`,
  `permMonomial_example1123_2314_sub_2341`, `erratum_example1123_minor_decomp_ne_displayed`

## Source correspondence

* `main.tex` (`arXiv:2406.00963v2`):
  - Abstract (line 536) & total nonnegativity order on `ℤ[x]` (lines 1349–1364) ->
    `isTotallyNonnegPoly_expMonomial_sub_iff_global`, `instPartialOrderExpMatrixWithMarginals`,
    `expMatrixWithMarginalsOrderEmbedding`, `expMatrixWithMarginalsOrderIsoDoubleCosetDual`
  - Theorem 2.6 (lines 1450–1538) -> `exists_bruhatCoverChain`, `IsMinorMonomialProduct`,
    `permMonomial_sub_mul_swap_eq_zero_or_isMinorMonomialProduct`,
    `isTotallyNonnegPoly_expMonomial_sub_tfae`,
    `isTotallyNonnegPoly_expMonomial_sub_iff_prefixSum_ge`,
    `isTotallyNonnegPoly_expMonomial_sub_iff_bruhatLE`,
    `isTotallyNonnegPoly_expMonomial_sub_iff_sum_minorMonomialProduct`
  - `\label{eq:3x3matrices}`,
    `\label{eq:star3x3matrices}` & worked `𝒜_{1123, 1222}` example (lines 1101–1143, 1543–1609) ->
    `exampleExpMatrix1`, `exampleExpMatrix2`, `exampleExpMatrix3`,
    `expMonomial_exampleExpMatrix1`, `expMonomial_exampleExpMatrix2`,
    `expMonomial_exampleExpMatrix3`, `permOfExpMatrix_exampleExpMatrix1`,
    `permOfExpMatrix_exampleExpMatrix2`, `permOfExpMatrix_exampleExpMatrix3`,
    `prefixSum_exampleExpMatrix1`, `prefixSum_exampleExpMatrix2`, `prefixSum_exampleExpMatrix3`,
    `examplePerm_bruhatLT_chain`, `example1123_monomialTNNLE_chain`,
    `permMonomial_example1123_one_sub_2134`, `permMonomial_example1123_one_sub_2314`,
    `permMonomial_example1123_2314_sub_2341`, `erratum_example1123_minor_decomp_ne_displayed`

## Formalization Notes

* **Erratum 2 (`main.tex` line 1594, `arXiv:2406.00963v2`)**: In the worked decomposition of
  `$(x_{1123,1222})^{1234,1234} - (x_{1123,1222})^{1234,2314}$`, the first telescoping term
  `$(x_{1123,1222})^{1234,1234} - (x_{1123,1222})^{1234,2134}$` vanishes identically because the
  repeated row indices `$[1, 1]$` and column indices `$[1, 2]$` yield the degenerate minor
  `$\det \begin{bmatrix} x_{1,1} & x_{1,2} \\ x_{1,1} & x_{1,2} \end{bmatrix} = 0$`
  (`permMonomial_example1123_one_sub_2134`). Line 1594 prints `$x_{2,2}$` in place of `$x_{1,2}$`
  in the `(2, 2)` entry of that first `2 × 2` matrix, producing a nonzero extra summand
  `$\det \begin{bmatrix} x_{1,1} & x_{1,2} \\ x_{1,1} & x_{2,2} \end{bmatrix} x_{2,2} x_{3,2}$`
  whose evaluation disagrees with the true monomial difference on totally positive `3 × 3`
  matrices (`erratum_example1123_minor_decomp_ne_displayed`), whereas the second summand alone
  equals the full difference (`permMonomial_example1123_one_sub_2314`).
-/

public section

namespace Papers.arxiv_2406_00963

open scoped Matrix BigOperators

/-! ### 1. Graded Bruhat covering chains in `Equiv.Perm (Fin r)` -/

private lemma exists_bruhatCoverChain_aux {r : ℕ} (p : ℕ) {u v : Equiv.Perm (Fin r)}
    (huv : (TauCeti.permCoxeterSystem r).BruhatLE u v)
    (hp : (TauCeti.permCoxeterSystem r).length v - (TauCeti.permCoxeterSystem r).length u = p) :
    ∃ (y : Fin (p + 1) → Equiv.Perm (Fin r)) (a b : Fin p → Fin r),
      y 0 = u ∧ y (Fin.last p) = v ∧ ∀ k : Fin p,
        a k < b k ∧ y k.castSucc (a k) < y k.castSucc (b k) ∧
        y k.succ = y k.castSucc * Equiv.swap (a k) (b k) ∧
        (TauCeti.permCoxeterSystem r).length (y k.succ) =
          (TauCeti.permCoxeterSystem r).length (y k.castSucc) + 1 := by
  induction p generalizing v with
  | zero =>
    have huv_eq : u = v := by by_contra hne; have := huv.length_lt_of_ne hne; omega
    exact ⟨fun _ ↦ u, Fin.elim0, Fin.elim0, rfl, huv_eq, fun k ↦ Fin.elim0 k⟩
  | succ q ih =>
    have hne : u ≠ v := by rintro rfl; omega
    obtain ⟨z, huz, hzv, hlen_zv⟩ := huv.exists_bruhatStep_of_ne hne
    have hlen_uz := huz.length_le
    obtain ⟨a₀, b₀, hab₀, hzab₀, hvz⟩ := Equiv.Perm.bruhatStep_permCoxeterSystem_iff.mp hzv
    obtain ⟨y', a', b', hy'0, hy'last, hstep⟩ := ih huz (by omega)
    let y : Fin (q + 2) → Equiv.Perm (Fin r) := Fin.snoc y' v
    let a : Fin (q + 1) → Fin r := Fin.snoc a' a₀
    let b : Fin (q + 1) → Fin r := Fin.snoc b' b₀
    refine ⟨y, a, b, by simpa [y] using hy'0, by simp [y], fun k ↦ ?_⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · have ha_last : a (Fin.last q) = a₀ := by dsimp only [a]; rw [Fin.snoc_last]
      have hb_last : b (Fin.last q) = b₀ := by dsimp only [b]; rw [Fin.snoc_last]
      have hcast : y (Fin.last q).castSucc = z := by
        dsimp only [y]; rw [Fin.snoc_castSucc, hy'last]
      have hsucc : y (Fin.last q).succ = v := by dsimp only [y]; rw [Fin.succ_last, Fin.snoc_last]
      rw [ha_last, hb_last, hcast, hsucc]; exact ⟨hab₀, hzab₀, hvz, hlen_zv.symm⟩
    · obtain ⟨haj, hzj, hyj, hlj⟩ := hstep j
      have ha_eq : a j.castSucc = a' j := by dsimp only [a]; rw [Fin.snoc_castSucc]
      have hb_eq : b j.castSucc = b' j := by dsimp only [b]; rw [Fin.snoc_castSucc]
      have hc_eq : y j.castSucc.castSucc = y' j.castSucc := by
        dsimp only [y]; rw [Fin.snoc_castSucc]
      have hs_eq : y j.castSucc.succ = y' j.succ := by
        dsimp only [y]; rw [← Fin.castSucc_succ, Fin.snoc_castSucc]
      rw [ha_eq, hb_eq, hc_eq, hs_eq]; exact ⟨haj, hzj, hyj, hlj⟩

/-- Every strong Bruhat comparison `u ≤ v` in `Equiv.Perm (Fin r)` admits a saturated covering
chain of length `ℓ(v) - ℓ(u)` in which each step right-multiplies by a transposition `swap a b`
with `a < b` and `y a < y b` and increases Coxeter length by `1`. -/
theorem exists_bruhatCoverChain {r : ℕ} {u v : Equiv.Perm (Fin r)}
    (huv : (TauCeti.permCoxeterSystem r).BruhatLE u v) :
    let p := (TauCeti.permCoxeterSystem r).length v - (TauCeti.permCoxeterSystem r).length u
    ∃ (y : Fin (p + 1) → Equiv.Perm (Fin r)) (a b : Fin p → Fin r),
      y 0 = u ∧ y (Fin.last p) = v ∧ ∀ k : Fin p,
        a k < b k ∧ y k.castSucc (a k) < y k.castSucc (b k) ∧
        y k.succ = y k.castSucc * Equiv.swap (a k) (b k) ∧
        (TauCeti.permCoxeterSystem r).length (y k.succ) =
          (TauCeti.permCoxeterSystem r).length (y k.castSucc) + 1 :=
  exists_bruhatCoverChain_aux _ huv rfl

/-! ### 2. Minor-monomial products and single Bruhat-step decomposition -/

/-- A polynomial `g ∈ ℤ[x]` is an `(M, O)`-minor-monomial product if `2 ≤ r`, `g ∈ 𝒜_{M, O}`, and
`g` factors as `det(x_{I, J})` for `2`-element index subsets `I, J ⊆ Fin n` multiplied by a
monic product of `r - 2` coordinate variables. -/
def IsMinorMonomialProduct {n r : ℕ} (M O : Fin r →o Fin n)
    (g : MvPolynomial (Fin n × Fin n) ℤ) : Prop :=
  2 ≤ r ∧ g ∈ multigradedComponent M O ∧
    ∃ (I J : Finset (Fin n)) (hI : I.card = 2) (hJ : J.card = 2)
      (u v : Fin (r - 2) → Fin n),
      g = ((indeterminateMatrix ℤ n).submatrix
            (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).det *
          ∏ k : Fin (r - 2), MvPolynomial.X (u k, v k)

theorem isMinorMonomialProduct_def {n r : ℕ} (M O : Fin r →o Fin n)
    (g : MvPolynomial (Fin n × Fin n) ℤ) :
    IsMinorMonomialProduct M O g ↔
      2 ≤ r ∧ g ∈ multigradedComponent M O ∧
        ∃ (I J : Finset (Fin n)) (hI : I.card = 2) (hJ : J.card = 2)
          (u v : Fin (r - 2) → Fin n),
          g = ((indeterminateMatrix ℤ n).submatrix
                (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).det *
              ∏ k : Fin (r - 2), MvPolynomial.X (u k, v k) := Iff.rfl

@[simp, grind =] theorem isMinorMonomialProduct_iff {n r : ℕ} (M O : Fin r →o Fin n)
    (g : MvPolynomial (Fin n × Fin n) ℤ) :
    IsMinorMonomialProduct M O g ↔
      2 ≤ r ∧ g ∈ multigradedComponent M O ∧
        ∃ (I J : Finset (Fin n)) (hI : I.card = 2) (hJ : J.card = 2)
          (u v : Fin (r - 2) → Fin n),
          g = ((indeterminateMatrix ℤ n).submatrix
                (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).det *
              ∏ k : Fin (r - 2), MvPolynomial.X (u k, v k) := Iff.rfl

/-- Every `2 × 2` minor-monomial product is a totally nonnegative polynomial. -/
theorem IsMinorMonomialProduct.isTotallyNonnegPoly {n r : ℕ} {M O : Fin r →o Fin n}
    {g : MvPolynomial (Fin n × Fin n) ℤ} (hg : IsMinorMonomialProduct M O g) :
    IsTotallyNonnegPoly g := by
  obtain ⟨_, _, I, J, hI, hJ, u, v, rfl⟩ := (isMinorMonomialProduct_iff M O g).mp hg
  exact (isTotallyNonnegPoly_det_submatrix (I.orderEmbOfFin hI).strictMono
    (J.orderEmbOfFin hJ).strictMono).mul
    (IsTotallyNonnegPoly.prod _ fun _ _ ↦ isTotallyNonnegPoly_X _)

/-- Any difference of two monic monomials whose exponent matrices have marginals `(M, O)` belongs
to `multigradedComponent M O`. -/
theorem expMonomial_sub_mem_multigradedComponent {n r : ℕ} (M O : Fin r →o Fin n)
    {C D : Matrix (Fin n) (Fin n) ℕ} (hC : HasMarginals M O C) (hD : HasMarginals M O D) :
    expMonomial ℤ C - expMonomial ℤ D ∈ multigradedComponent M O :=
  (multigradedComponent M O).sub_mem
    ((expMonomial_mem_multigradedComponent_iff M O).mpr hC)
    ((expMonomial_mem_multigradedComponent_iff M O).mpr hD)

private lemma coe_orderEmbOfFin_pair {α : Type*} [LinearOrder α] {x y : α} (hxy : x < y) :
    (({x, y} : Finset α).orderEmbOfFin (Finset.card_pair hxy.ne) : Fin 2 → α) = ![x, y] := by
  let hs : ({x, y} : Finset α).card = 2 := Finset.card_pair hxy.ne
  let e := ({x, y} : Finset α).orderEmbOfFin hs
  have h0m : e 0 ∈ ({x, y} : Finset α) := Finset.orderEmbOfFin_mem _ hs 0
  have h1m : e 1 ∈ ({x, y} : Finset α) := Finset.orderEmbOfFin_mem _ hs 1
  rw [Finset.mem_insert, Finset.mem_singleton] at h0m h1m
  have hlt : e 0 < e 1 := e.strictMono (by decide)
  have he0 : e 0 = x := by
    rcases h0m with h0x | h0y
    · exact h0x
    · rcases h1m with h1x | h1y
      · rw [h0y, h1x] at hlt; exact False.elim (lt_asymm hxy hlt)
      · rw [h0y, h1y] at hlt; exact False.elim (lt_irrefl y hlt)
  have he1 : e 1 = y := by
    rcases h1m with h1x | h1y
    · rw [he0, h1x] at hlt; exact False.elim (lt_irrefl x hlt)
    · exact h1y
  funext i; fin_cases i
  · exact he0
  · exact he1

/-- When `M a = M b` or `O (y a) = O (y b)`, right-multiplying `y` by `swap a b` preserves
`permMonomial ℤ M O 1 y`, so the single-step monomial difference vanishes. -/
theorem permMonomial_sub_mul_swap_eq_zero {n r : ℕ} (M O : Fin r →o Fin n)
    (y : Equiv.Perm (Fin r)) {a b : Fin r} (hab : a < b)
    (hdeg : M a = M b ∨ O (y a) = O (y b)) :
    permMonomial ℤ M O 1 y - permMonomial ℤ M O 1 (y * Equiv.swap a b) = 0 := by
  rw [permMonomial_sub_mul_swap M O y hab]
  rcases hdeg with hM | hO
  · rw [Matrix.det_zero_of_row_eq (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
      (by ext j; simp [hM]), zero_mul]
  · rw [Matrix.det_zero_of_column_eq (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
      (fun i ↦ by simp [hO]), zero_mul]

/-- When `M a < M b` and `O (y a) < O (y b)` with `a < b`, the single-step monomial difference
`(x_{M, O})^{1, y} - (x_{M, O})^{1, y (a b)}` is an `(M, O)`-minor-monomial product. -/
theorem isMinorMonomialProduct_permMonomial_sub_mul_swap {n r : ℕ} (M O : Fin r →o Fin n)
    (y : Equiv.Perm (Fin r)) {a b : Fin r} (hab : a < b)
    (hM : M a < M b) (hO : O (y a) < O (y b)) :
    IsMinorMonomialProduct M O
      (permMonomial ℤ M O 1 y - permMonomial ℤ M O 1 (y * Equiv.swap a b)) := by
  have hr : 2 ≤ r := by have : a.val < b.val := hab; have := b.isLt; omega
  have hmem := (multigradedComponent M O).sub_mem (permMonomial_mem_multigradedComponent M O 1 y)
    (permMonomial_mem_multigradedComponent M O 1 (y * Equiv.swap a b))
  have hb_mem : b ∈ (Finset.univ : Finset (Fin r)).erase a :=
    Finset.mem_erase.mpr ⟨hab.ne.symm, Finset.mem_univ b⟩
  have hS : ((Finset.univ : Finset (Fin r)).erase a |>.erase b).card = r - 2 := by
    rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_fin]; omega
  let e : Fin (r - 2) ↪o Fin r := ((Finset.univ.erase a).erase b).orderEmbOfFin hS
  have hmap : Finset.univ.map e.toEmbedding = (Finset.univ.erase a).erase b := by
    ext k; simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    change k ∈ Set.range e ↔ _; rw [Finset.range_orderEmbOfFin _ hS, Finset.mem_coe]
  refine ⟨hr, hmem, {M a, M b}, {O (y a), O (y b)}, Finset.card_pair hM.ne,
    Finset.card_pair hO.ne, fun k ↦ M (e k), fun k ↦ O (y (e k)), ?_⟩
  rw [permMonomial_sub_mul_swap M O y hab, coe_orderEmbOfFin_pair hM, coe_orderEmbOfFin_pair hO,
    ← hmap, Finset.prod_map]; rfl

/-- For any Bruhat ascent `a < b` with `y a < y b`, the single-step monomial difference
`(x_{M, O})^{1, y} - (x_{M, O})^{1, y (a b)}` either equals `0` (when `M a = M b` or
`O (y a) = O (y b)`) or is an `(M, O)`-minor-monomial product. -/
theorem permMonomial_sub_mul_swap_eq_zero_or_isMinorMonomialProduct {n r : ℕ}
    (M O : Fin r →o Fin n) (y : Equiv.Perm (Fin r)) {a b : Fin r}
    (hab : a < b) (hy : y a < y b) :
    permMonomial ℤ M O 1 y - permMonomial ℤ M O 1 (y * Equiv.swap a b) = 0 ∨
      IsMinorMonomialProduct M O
        (permMonomial ℤ M O 1 y - permMonomial ℤ M O 1 (y * Equiv.swap a b)) := by
  by_cases hdeg : M a = M b ∨ O (y a) = O (y b)
  · exact Or.inl (permMonomial_sub_mul_swap_eq_zero M O y hab hdeg)
  · push Not at hdeg
    exact Or.inr (isMinorMonomialProduct_permMonomial_sub_mul_swap M O y hab
      (lt_of_le_of_ne (M.monotone hab.le) hdeg.1) (lt_of_le_of_ne (O.monotone hy.le) hdeg.2))

/-! ### 3. Four-way characterization of totally nonnegative monomial differences -/

private lemma sum_castSucc_sub_succ {A : Type*} [AddCommGroup A] (p : ℕ)
    (f : Fin (p + 1) → A) :
    ∑ k : Fin p, (f k.castSucc - f k.succ) = f 0 - f (Fin.last p) := by
  induction p with
  | zero => simp
  | succ q ih =>
    rw [Fin.sum_univ_castSucc]
    have hcongr : (∑ i : Fin q, (f i.castSucc.castSucc - f i.castSucc.succ)) =
        ∑ i : Fin q, (f i.castSucc.castSucc - f i.succ.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.castSucc_succ]
    rw [hcongr, ih (fun j ↦ f j.castSucc), Fin.castSucc_zero, Fin.succ_last]
    abel

private lemma list_sum_filter_ne_zero {A : Type*} [AddCommMonoid A] [DecidableEq A]
    (L : List A) : (L.filter (· ≠ 0)).sum = L.sum := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons]
    by_cases hx : x = 0
    · rw [decide_eq_false (not_not.mpr hx)]; simp only [Bool.false_eq_true, ↓reduceIte,
        List.sum_cons, hx, zero_add, ih]
    · rw [decide_eq_true hx]; simp only [↓reduceIte, List.sum_cons, ih]

private lemma prefixSum_ge_of_isTotallyNonnegPoly_expMonomial_sub {n : ℕ}
    {C D : Matrix (Fin n) (Fin n) ℕ}
    (h : IsTotallyNonnegPoly (expMonomial ℤ C - expMonomial ℤ D)) :
    ∀ i j : Fin n, prefixSum D i j ≤ prefixSum C i j := by
  by_contra hnot; push Not at hnot; obtain ⟨i₀, j₀, hij₀⟩ := hnot
  let S : Finset (Fin n ×ₗ Fin n) := Finset.univ.filter fun p : Fin n ×ₗ Fin n ↦
    prefixSum C (ofLex p).1 (ofLex p).2 < prefixSum D (ofLex p).1 (ofLex p).2
  have hS : S.Nonempty := ⟨toLex (i₀, j₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij₀⟩⟩
  let k : Fin n := (ofLex (S.min' hS)).1; let l : Fin n := (ofLex (S.min' hS)).2
  have hlt : prefixSum C k l < prefixSum D k l := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have heval := (isTotallyNonnegPoly_iff _).mp h (stepMatrix k l 2)
    (isTotallyNonneg_stepMatrix_of_one_le k l (by norm_num))
  rw [map_sub, sub_nonneg, evalMatrix_expMonomial_stepMatrix,
    evalMatrix_expMonomial_stepMatrix] at heval
  exact not_lt_of_ge heval (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hlt)

private lemma bruhatLE_permOfExpMatrix_iff_prefixSum_ge {n r : ℕ} (M O : Fin r →o Fin n)
    {C D : Matrix (Fin n) (Fin n) ℕ} (hC : HasMarginals M O C) (hD : HasMarginals M O D) :
    (TauCeti.permCoxeterSystem r).BruhatLE (permOfExpMatrix M O C hC) (permOfExpMatrix M O D hD) ↔
      ∀ i j : Fin n, prefixSum D i j ≤ prefixSum C i j := by
  have hdc : DoubleCosetBruhatLE M O (permOfExpMatrix M O C hC) (permOfExpMatrix M O D hD) ↔
      (TauCeti.permCoxeterSystem r).BruhatLE
        (permOfExpMatrix M O C hC) (permOfExpMatrix M O D hD) := by
    rw [doubleCosetBruhatLE_iff,
      (isMinimalDoubleCosetRep_permOfExpMatrix M O C hC).minimalDoubleCosetRep_eq,
      (isMinimalDoubleCosetRep_permOfExpMatrix M O D hD).minimalDoubleCosetRep_eq]
  rw [← hdc, doubleCosetBruhatLE_iff_prefixSum_ge,
    expMatrixOfPerm_permOfExpMatrix M O C hC, expMatrixOfPerm_permOfExpMatrix M O D hD]

private lemma exists_minorMonomialProduct_sum_of_bruhatLE {n r : ℕ} (M O : Fin r →o Fin n)
    {C D : Matrix (Fin n) (Fin n) ℕ} (hC : HasMarginals M O C) (hD : HasMarginals M O D)
    (hbruhat : (TauCeti.permCoxeterSystem r).BruhatLE
      (permOfExpMatrix M O C hC) (permOfExpMatrix M O D hD)) :
    ∃ L : List (MvPolynomial (Fin n × Fin n) ℤ),
      (∀ g ∈ L, IsMinorMonomialProduct M O g) ∧ expMonomial ℤ C - expMonomial ℤ D = L.sum := by
  classical
  let p := (TauCeti.permCoxeterSystem r).length (permOfExpMatrix M O D hD) -
    (TauCeti.permCoxeterSystem r).length (permOfExpMatrix M O C hC)
  obtain ⟨y, a, b, hy0, hylast, hchain⟩ := exists_bruhatCoverChain hbruhat
  let d : Fin p → MvPolynomial (Fin n × Fin n) ℤ :=
    fun k ↦ permMonomial ℤ M O 1 (y k.castSucc) - permMonomial ℤ M O 1 (y k.succ)
  let L₀ : List (MvPolynomial (Fin n × Fin n) ℤ) := (List.finRange p).map d
  refine ⟨L₀.filter (· ≠ 0), fun g hg ↦ ?_, ?_⟩
  · obtain ⟨hg_mem, hg_ne⟩ := List.mem_filter.mp hg
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hg_mem
    obtain ⟨hab, hyab, hysucc, _⟩ := hchain k
    have hstep := permMonomial_sub_mul_swap_eq_zero_or_isMinorMonomialProduct M O (y k.castSucc)
      hab hyab
    have hne : d k ≠ 0 := of_decide_eq_true hg_ne
    dsimp only [d] at hne ⊢; rw [hysucc] at hne ⊢
    exact hstep.resolve_left hne
  · rw [list_sum_filter_ne_zero]
    have hsum : L₀.sum = ∑ k : Fin p, d k := by simp [L₀, Fin.sum_univ_def]
    rw [hsum, sum_castSucc_sub_succ p (fun k ↦ permMonomial ℤ M O 1 (y k)), hy0, hylast,
      permMonomial_permOfExpMatrix ℤ M O C hC, permMonomial_permOfExpMatrix ℤ M O D hD]

private lemma isTotallyNonnegPoly_list_sum_of_isMinorMonomialProduct {n r : ℕ}
    (M O : Fin r →o Fin n) {L : List (MvPolynomial (Fin n × Fin n) ℤ)}
    (hL : ∀ g ∈ L, IsMinorMonomialProduct M O g) : IsTotallyNonnegPoly L.sum := by
  induction L with
  | nil => exact isTotallyNonnegPoly_zero
  | cons g gs ih =>
    rw [List.sum_cons]
    exact (hL g List.mem_cons_self).isTotallyNonnegPoly.add
      (ih fun g' hg' ↦ hL g' (List.mem_cons_of_mem g hg'))

/-- For exponent matrices `C, D` with row and column marginals `(M, O)`, the following four
conditions on `f(x) = x^C - x^D ∈ 𝒜_{M, O}` are equivalent:
1. `f(x)` is a totally nonnegative polynomial;
2. `C^* ≥ D^*` entrywise on cumulative upper-left prefix sums;
3. `w(C) ≤ w(D)` in strong Bruhat order on `Equiv.Perm (Fin r)`;
4. `f(x)` is a finite sum of `(M, O)`-minor-monomial products in `𝒜_{M, O}`. -/
theorem isTotallyNonnegPoly_expMonomial_sub_tfae {n r : ℕ} (M O : Fin r →o Fin n)
    {C D : Matrix (Fin n) (Fin n) ℕ} (hC : HasMarginals M O C) (hD : HasMarginals M O D) :
    [ IsTotallyNonnegPoly (expMonomial ℤ C - expMonomial ℤ D),
      ∀ i j : Fin n, prefixSum D i j ≤ prefixSum C i j,
      (TauCeti.permCoxeterSystem r).BruhatLE
        (permOfExpMatrix M O C hC) (permOfExpMatrix M O D hD),
      ∃ L : List (MvPolynomial (Fin n × Fin n) ℤ),
        (∀ g ∈ L, IsMinorMonomialProduct M O g) ∧
          expMonomial ℤ C - expMonomial ℤ D = L.sum ].TFAE := by
  have h12 := prefixSum_ge_of_isTotallyNonnegPoly_expMonomial_sub (C := C) (D := D)
  have h23 := (bruhatLE_permOfExpMatrix_iff_prefixSum_ge M O hC hD).symm
  have h34 := exists_minorMonomialProduct_sum_of_bruhatLE M O hC hD
  have h41 : (∃ L : List (MvPolynomial (Fin n × Fin n) ℤ),
        (∀ g ∈ L, IsMinorMonomialProduct M O g) ∧
          expMonomial ℤ C - expMonomial ℤ D = L.sum) →
      IsTotallyNonnegPoly (expMonomial ℤ C - expMonomial ℤ D) :=
    fun ⟨_, hL, heq⟩ ↦ heq ▸ isTotallyNonnegPoly_list_sum_of_isMinorMonomialProduct M O hL
  refine List.tfae_of_forall (b := ∀ i j : Fin n, prefixSum D i j ≤ prefixSum C i j) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨⟨h12, fun h ↦ h41 (h34 (h23.mp h))⟩, trivial,
    ⟨fun h ↦ h23.mpr h, h23.mp⟩, ⟨fun h ↦ h12 (h41 h), fun h ↦ h34 (h23.mp h)⟩⟩

/-- For `C, D` with marginals `(M, O)`, `expMonomial ℤ C - expMonomial ℤ D` is totally nonnegative
if and only if `prefixSum D i j ≤ prefixSum C i j` for all `i, j`. -/
theorem isTotallyNonnegPoly_expMonomial_sub_iff_prefixSum_ge {n r : ℕ} (M O : Fin r →o Fin n)
    {C D : Matrix (Fin n) (Fin n) ℕ} (hC : HasMarginals M O C) (hD : HasMarginals M O D) :
    IsTotallyNonnegPoly (expMonomial ℤ C - expMonomial ℤ D) ↔
      ∀ i j : Fin n, prefixSum D i j ≤ prefixSum C i j :=
  ⟨prefixSum_ge_of_isTotallyNonnegPoly_expMonomial_sub, fun h ↦ by
    obtain ⟨_, hL, heq⟩ := exists_minorMonomialProduct_sum_of_bruhatLE M O hC hD
      ((bruhatLE_permOfExpMatrix_iff_prefixSum_ge M O hC hD).mpr h)
    exact heq ▸ isTotallyNonnegPoly_list_sum_of_isMinorMonomialProduct M O hL⟩

/-- For `C, D` with marginals `(M, O)`, `expMonomial ℤ C - expMonomial ℤ D` is totally nonnegative
if and only if `permOfExpMatrix M O C hC ≤ permOfExpMatrix M O D hD` in strong Bruhat order. -/
theorem isTotallyNonnegPoly_expMonomial_sub_iff_bruhatLE {n r : ℕ} (M O : Fin r →o Fin n)
    {C D : Matrix (Fin n) (Fin n) ℕ} (hC : HasMarginals M O C) (hD : HasMarginals M O D) :
    IsTotallyNonnegPoly (expMonomial ℤ C - expMonomial ℤ D) ↔
      (TauCeti.permCoxeterSystem r).BruhatLE
        (permOfExpMatrix M O C hC) (permOfExpMatrix M O D hD) :=
  (isTotallyNonnegPoly_expMonomial_sub_iff_prefixSum_ge M O hC hD).trans
    (bruhatLE_permOfExpMatrix_iff_prefixSum_ge M O hC hD).symm

/-- For `C, D` with marginals `(M, O)`, `expMonomial ℤ C - expMonomial ℤ D` is totally nonnegative
if and only if it decomposes as a finite sum of `(M, O)`-minor-monomial products. -/
theorem isTotallyNonnegPoly_expMonomial_sub_iff_sum_minorMonomialProduct {n r : ℕ}
    (M O : Fin r →o Fin n) {C D : Matrix (Fin n) (Fin n) ℕ}
    (hC : HasMarginals M O C) (hD : HasMarginals M O D) :
    IsTotallyNonnegPoly (expMonomial ℤ C - expMonomial ℤ D) ↔
      ∃ L : List (MvPolynomial (Fin n × Fin n) ℤ),
        (∀ g ∈ L, IsMinorMonomialProduct M O g) ∧
          expMonomial ℤ C - expMonomial ℤ D = L.sum :=
  ⟨fun h ↦ exists_minorMonomialProduct_sum_of_bruhatLE M O hC hD
      ((isTotallyNonnegPoly_expMonomial_sub_iff_bruhatLE M O hC hD).mp h),
    fun ⟨_, hL, heq⟩ ↦ heq ▸ isTotallyNonnegPoly_list_sum_of_isMinorMonomialProduct M O hL⟩

/-- Unconditional global characterization of totally nonnegative monomial differences in `ℤ[x]`:
for arbitrary exponent matrices `C, D : Matrix (Fin n) (Fin n) ℕ`, `expMonomial ℤ C -
expMonomial ℤ D` is totally nonnegative if and only if `C` and `D` have equal row sums, equal
column sums, and satisfy `prefixSum D i j ≤ prefixSum C i j` for all `i, j`. -/
theorem isTotallyNonnegPoly_expMonomial_sub_iff_global {n : ℕ}
    (C D : Matrix (Fin n) (Fin n) ℕ) :
    IsTotallyNonnegPoly (expMonomial ℤ C - expMonomial ℤ D) ↔
      (∀ i : Fin n, ∑ j : Fin n, C i j = ∑ j : Fin n, D i j) ∧
        (∀ j : Fin n, ∑ i : Fin n, C i j = ∑ i : Fin n, D i j) ∧
        (∀ i j : Fin n, prefixSum D i j ≤ prefixSum C i j) := by
  refine ⟨fun h ↦ ?_, fun ⟨hrow, hcol, hpref⟩ ↦ ?_⟩
  · obtain ⟨hrow, hcol⟩ := marginals_eq_of_monomialTNNLE ((monomialTNNLE_iff _ _).mpr h)
    exact ⟨fun i ↦ (hrow i).symm, fun j ↦ (hcol j).symm,
      prefixSum_ge_of_isTotallyNonnegPoly_expMonomial_sub h⟩
  · let idx := multigradedIndexOfMatrix C
    have hC : HasMarginals idx.2.1 idx.2.2 C := hasMarginals_multigradedIndexOfMatrix C
    have hD : HasMarginals idx.2.1 idx.2.2 D :=
      (hasMarginals_iff idx.2.1 idx.2.2 D).mpr
        ⟨fun i ↦ (hrow i).symm.trans (hC.row_sum i), fun j ↦ (hcol j).symm.trans (hC.col_sum j)⟩
    exact (isTotallyNonnegPoly_expMonomial_sub_iff_prefixSum_ge idx.2.1 idx.2.2 hC hD).mpr hpref

/-! ### 4. Multigraded poset restriction and dual double-coset order isomorphism -/

/-- Partial order on `ExpMatrixWithMarginals M O` induced by the total nonnegativity order `≤_T`
on monic monomials (`C ≤ D` iff `expMonomial ℤ D - expMonomial ℤ C` is totally nonnegative). -/
instance instPartialOrderExpMatrixWithMarginals {n r : ℕ} (M O : Fin r →o Fin n) :
    PartialOrder (ExpMatrixWithMarginals M O) where
  le C D := MonomialTNNLE (expMonomial ℤ C.1) (expMonomial ℤ D.1)
  le_refl C := monomialTNNLE_refl (expMonomial ℤ C.1)
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm C D h₁ h₂ := Subtype.ext (expMonomial_eq_of_monomialTNNLE_antisymm h₁ h₂)

@[simp, grind =] theorem expMatrixWithMarginals_le_iff {n r : ℕ} {M O : Fin r →o Fin n}
    (C D : ExpMatrixWithMarginals M O) :
    C ≤ D ↔ MonomialTNNLE (expMonomial ℤ C.1) (expMonomial ℤ D.1) := Iff.rfl

/-- Order embedding of the `(M, O)`-component exponent matrices into the global monic-monomial
poset `MonomialZx n`. -/
noncomputable def expMatrixWithMarginalsOrderEmbedding {n r : ℕ} (M O : Fin r →o Fin n) :
    ExpMatrixWithMarginals M O ↪o MonomialZx n where
  toFun C := MonomialZx.ofExp C.1
  inj' C D h := by
    have hv : (MonomialZx.ofExp C.1).1 = (MonomialZx.ofExp D.1).1 := congrArg Subtype.val h
    rw [MonomialZx.val_ofExp, MonomialZx.val_ofExp] at hv
    exact Subtype.ext (expMonomial_injective ℤ hv)
  map_rel_iff' {C D} := by
    change MonomialZx.ofExp C.1 ≤ MonomialZx.ofExp D.1 ↔ C ≤ D
    rw [monomialZx_le_iff, MonomialZx.val_ofExp, MonomialZx.val_ofExp,
      expMatrixWithMarginals_le_iff]

@[simp, grind =] theorem expMatrixWithMarginalsOrderEmbedding_apply {n r : ℕ}
    (M O : Fin r →o Fin n) (C : ExpMatrixWithMarginals M O) :
    expMatrixWithMarginalsOrderEmbedding M O C = MonomialZx.ofExp C.1 := by
  change MonomialZx.ofExp C.1 = MonomialZx.ofExp C.1; rfl

/-- Order isomorphism between `ExpMatrixWithMarginals M O` (under the total nonnegativity order
`≤_T`) and the order dual `(MODoubleCosetQuotient M O)ᵒᵈ` of the `(M, O)`-parabolic double-coset
Bruhat poset. -/
noncomputable def expMatrixWithMarginalsOrderIsoDoubleCosetDual {n r : ℕ}
    (M O : Fin r →o Fin n) :
    ExpMatrixWithMarginals M O ≃o (MODoubleCosetQuotient M O)ᵒᵈ where
  toEquiv := (moDoubleCosetQuotientEquivExpMatrix M O).symm.trans OrderDual.toDual
  map_rel_iff' {C D} := by
    simp only [Equiv.trans_apply, OrderDual.toDual_le_toDual,
      moDoubleCosetQuotientEquivExpMatrix_symm_apply, mkMODoubleCosetQuotient_le_iff,
      doubleCosetBruhatLE_iff,
      (isMinimalDoubleCosetRep_permOfExpMatrix M O D.1 D.2).minimalDoubleCosetRep_eq,
      (isMinimalDoubleCosetRep_permOfExpMatrix M O C.1 C.2).minimalDoubleCosetRep_eq,
      expMatrixWithMarginals_le_iff, monomialTNNLE_iff]
    exact (isTotallyNonnegPoly_expMonomial_sub_iff_bruhatLE M O D.2 C.2).symm

@[simp, grind =] theorem expMatrixWithMarginalsOrderIsoDoubleCosetDual_apply {n r : ℕ}
    (M O : Fin r →o Fin n) (C : ExpMatrixWithMarginals M O) :
    expMatrixWithMarginalsOrderIsoDoubleCosetDual M O C =
      OrderDual.toDual (mkMODoubleCosetQuotient M O (permOfExpMatrix M O C.1 C.2)) := by
  simp [expMatrixWithMarginalsOrderIsoDoubleCosetDual]

@[simp, grind =] theorem expMatrixWithMarginalsOrderIsoDoubleCosetDual_symm_apply_mk {n r : ℕ}
    (M O : Fin r →o Fin n) (w : Equiv.Perm (Fin r)) :
    ((expMatrixWithMarginalsOrderIsoDoubleCosetDual M O).symm
      (OrderDual.toDual (mkMODoubleCosetQuotient M O w))).1 = expMatrixOfPerm M O 1 w := by
  change (moDoubleCosetQuotientEquivExpMatrix M O (mkMODoubleCosetQuotient M O w)).1 = _
  exact moDoubleCosetQuotientEquivExpMatrix_mk M O w

/-! ### 5. Worked example on `𝒜_{1123, 1222}` and formalization note on minor decomposition -/

/-- First `3 × 3` exponent matrix `[[1, 1, 0], [0, 1, 0], [0, 1, 0]]` in `𝒜_{1123, 1222}`. -/
def exampleExpMatrix1 : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of ![![1, 1, 0], ![0, 1, 0], ![0, 1, 0]]
theorem exampleExpMatrix1_def :
    exampleExpMatrix1 = Matrix.of ![![1, 1, 0], ![0, 1, 0], ![0, 1, 0]] := by rfl
@[simp, grind =] theorem exampleExpMatrix1_apply (i j : Fin 3) :
    exampleExpMatrix1 i j =
      (![![1, 1, 0], ![0, 1, 0], ![0, 1, 0]] : Fin 3 → Fin 3 → ℕ) i j := by rfl

/-- Second `3 × 3` exponent matrix `[[0, 2, 0], [1, 0, 0], [0, 1, 0]]` in `𝒜_{1123, 1222}`. -/
def exampleExpMatrix2 : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of ![![0, 2, 0], ![1, 0, 0], ![0, 1, 0]]
theorem exampleExpMatrix2_def :
    exampleExpMatrix2 = Matrix.of ![![0, 2, 0], ![1, 0, 0], ![0, 1, 0]] := by rfl
@[simp, grind =] theorem exampleExpMatrix2_apply (i j : Fin 3) :
    exampleExpMatrix2 i j =
      (![![0, 2, 0], ![1, 0, 0], ![0, 1, 0]] : Fin 3 → Fin 3 → ℕ) i j := by rfl

/-- Third `3 × 3` exponent matrix `[[0, 2, 0], [0, 1, 0], [1, 0, 0]]` in `𝒜_{1123, 1222}`. -/
def exampleExpMatrix3 : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of ![![0, 2, 0], ![0, 1, 0], ![1, 0, 0]]
theorem exampleExpMatrix3_def :
    exampleExpMatrix3 = Matrix.of ![![0, 2, 0], ![0, 1, 0], ![1, 0, 0]] := by rfl
@[simp, grind =] theorem exampleExpMatrix3_apply (i j : Fin 3) :
    exampleExpMatrix3 i j =
      (![![0, 2, 0], ![0, 1, 0], ![1, 0, 0]] : Fin 3 → Fin 3 → ℕ) i j := by rfl

private lemma hasMarginals_example_check {C : Matrix (Fin 3) (Fin 3) ℕ}
    (hr : ∀ i : Fin 3, C i 0 + C i 1 + C i 2 = (![2, 1, 1] : Fin 3 → ℕ) i)
    (hc : ∀ j : Fin 3, C 0 j + C 1 j + C 2 j = (![1, 3, 0] : Fin 3 → ℕ) j) :
    HasMarginals exampleRow1123 exampleCol1222 C := by
  have hr0 : multisetMultiplicity exampleRow1123 0 = 2 := by
    rw [multisetMultiplicity_def]; simp only [exampleRow1123_apply]; decide
  have hr1 : multisetMultiplicity exampleRow1123 1 = 1 := by
    rw [multisetMultiplicity_def]; simp only [exampleRow1123_apply]; decide
  have hr2 : multisetMultiplicity exampleRow1123 2 = 1 := by
    rw [multisetMultiplicity_def]; simp only [exampleRow1123_apply]; decide
  have hc0 : multisetMultiplicity exampleCol1222 0 = 1 := by
    rw [multisetMultiplicity_def]; simp only [exampleCol1222_apply]; decide
  have hc1 : multisetMultiplicity exampleCol1222 1 = 3 := by
    rw [multisetMultiplicity_def]; simp only [exampleCol1222_apply]; decide
  have hc2 : multisetMultiplicity exampleCol1222 2 = 0 := by
    rw [multisetMultiplicity_def]; simp only [exampleCol1222_apply]; decide
  rw [hasMarginals_iff]; refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · have hi := hr i; fin_cases i <;> (rw [Fin.sum_univ_three]; simpa [hr0, hr1, hr2] using hi)
  · have hj := hc j; fin_cases j <;> (rw [Fin.sum_univ_three]; simpa [hc0, hc1, hc2] using hj)

/-- `exampleExpMatrix1` has row and column marginals `(1123, 1222)`. -/
theorem hasMarginals_exampleExpMatrix1 :
    HasMarginals exampleRow1123 exampleCol1222 exampleExpMatrix1 :=
  hasMarginals_example_check (fun i ↦ by fin_cases i <;> decide)
    (fun j ↦ by fin_cases j <;> decide)

/-- `exampleExpMatrix2` has row and column marginals `(1123, 1222)`. -/
theorem hasMarginals_exampleExpMatrix2 :
    HasMarginals exampleRow1123 exampleCol1222 exampleExpMatrix2 :=
  hasMarginals_example_check (fun i ↦ by fin_cases i <;> decide)
    (fun j ↦ by fin_cases j <;> decide)

/-- `exampleExpMatrix3` has row and column marginals `(1123, 1222)`. -/
theorem hasMarginals_exampleExpMatrix3 :
    HasMarginals exampleRow1123 exampleCol1222 exampleExpMatrix3 :=
  hasMarginals_example_check (fun i ↦ by fin_cases i <;> decide)
    (fun j ↦ by fin_cases j <;> decide)

/-- Explicit coordinate-variable expansion `x_{1,1} x_{1,2} x_{2,2} x_{3,2}` of
`expMonomial R exampleExpMatrix1` in `0`-indexed `Fin 3` coordinates. -/
theorem expMonomial_exampleExpMatrix1 (R : Type*) [CommSemiring R] :
    expMonomial R exampleExpMatrix1 =
      MvPolynomial.X ((0 : Fin 3), (0 : Fin 3)) * MvPolynomial.X ((0 : Fin 3), (1 : Fin 3)) *
        MvPolynomial.X ((1 : Fin 3), (1 : Fin 3)) *
        MvPolynomial.X ((2 : Fin 3), (1 : Fin 3)) := by
  rw [expMonomial_eq_prod]
  simp only [Fin.prod_univ_three, exampleExpMatrix1_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Explicit coordinate-variable expansion `x_{1,2}^2 x_{2,1} x_{3,2}` of
`expMonomial R exampleExpMatrix2` in `0`-indexed `Fin 3` coordinates. -/
theorem expMonomial_exampleExpMatrix2 (R : Type*) [CommSemiring R] :
    expMonomial R exampleExpMatrix2 =
      MvPolynomial.X ((0 : Fin 3), (1 : Fin 3)) ^ 2 *
        MvPolynomial.X ((1 : Fin 3), (0 : Fin 3)) *
        MvPolynomial.X ((2 : Fin 3), (1 : Fin 3)) := by
  rw [expMonomial_eq_prod]
  simp only [Fin.prod_univ_three, exampleExpMatrix2_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Explicit coordinate-variable expansion `x_{1,2}^2 x_{2,2} x_{3,1}` of
`expMonomial R exampleExpMatrix3` in `0`-indexed `Fin 3` coordinates. -/
theorem expMonomial_exampleExpMatrix3 (R : Type*) [CommSemiring R] :
    expMonomial R exampleExpMatrix3 =
      MvPolynomial.X ((0 : Fin 3), (1 : Fin 3)) ^ 2 *
        MvPolynomial.X ((1 : Fin 3), (1 : Fin 3)) *
        MvPolynomial.X ((2 : Fin 3), (0 : Fin 3)) := by
  rw [expMonomial_eq_prod]
  simp only [Fin.prod_univ_three, exampleExpMatrix3_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; ring

/-- The adjacent transposition `2134 ∈ S_4` (`Equiv.swap 0 1` on `Fin 4`). -/
def examplePerm2134 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
theorem examplePerm2134_def : examplePerm2134 = Equiv.swap (0 : Fin 4) 1 := by rfl
@[simp, grind =] theorem examplePerm2134_apply (k : Fin 4) :
    examplePerm2134 k = Equiv.swap (0 : Fin 4) 1 k := by rfl

/-- The permutation `2314 ∈ S_4` (`![1, 2, 0, 3]` on `Fin 4`). -/
def examplePerm2314 : Equiv.Perm (Fin 4) where
  toFun := ![1, 2, 0, 3]
  invFun := ![2, 0, 1, 3]
  left_inv k := by revert k; decide
  right_inv k := by revert k; decide
theorem examplePerm2314_def : (examplePerm2314 : Fin 4 → Fin 4) = ![1, 2, 0, 3] := by rfl
@[simp, grind =] theorem examplePerm2314_apply (k : Fin 4) :
    examplePerm2314 k = (![1, 2, 0, 3] : Fin 4 → Fin 4) k := by rfl

/-- The permutation `2341 ∈ S_4` (`![1, 2, 3, 0]` on `Fin 4`). -/
def examplePerm2341 : Equiv.Perm (Fin 4) where
  toFun := ![1, 2, 3, 0]
  invFun := ![3, 0, 1, 2]
  left_inv k := by revert k; decide
  right_inv k := by revert k; decide
theorem examplePerm2341_def : (examplePerm2341 : Fin 4 → Fin 4) = ![1, 2, 3, 0] := by rfl
@[simp, grind =] theorem examplePerm2341_apply (k : Fin 4) :
    examplePerm2341 k = (![1, 2, 3, 0] : Fin 4 → Fin 4) k := by rfl

private lemma isMinimalDoubleCosetRep_example1123 {d : Equiv.Perm (Fin 4)}
    (hL1 : d⁻¹ 1 ≤ d⁻¹ 2) (hL2 : d⁻¹ 2 ≤ d⁻¹ 3) (hR0 : d 0 ≤ d 1) :
    (TauCeti.permCoxeterSystem 4).IsMinimalDoubleCosetRep
      (parabolicGenSet exampleCol1222) (parabolicGenSet exampleRow1123) d := by
  have hs (k : Fin 3) : TauCeti.BraidGroup.strand (n := 4) k = ⟨k.val, by omega⟩ :=
    Fin.ext (by simp [TauCeti.BraidGroup.val_strand])
  have hss (k : Fin 3) : TauCeti.BraidGroup.strandSucc (n := 4) k = ⟨k.val + 1, by omega⟩ :=
    Fin.ext (by simp [TauCeti.BraidGroup.val_strandSucc])
  rw [CoxeterSystem.isMinimalDoubleCosetRep_iff]
  refine ⟨fun i hi hd ↦ ?_, fun j hj hd ↦ ?_⟩
  · rw [mem_parabolicGenSet] at hi
    have hlt := TauCeti.isLeftDescent_permCoxeterSystem_iff.mp hd
    rw [hs i, hss i] at hi hlt
    fin_cases i
    · simp at hi
    · exact not_lt_of_ge hL1 hlt
    · exact not_lt_of_ge hL2 hlt
  · rw [mem_parabolicGenSet] at hj
    have hlt := TauCeti.isRightDescent_permCoxeterSystem_iff.mp hd
    rw [hs j, hss j] at hj hlt
    fin_cases j
    · exact not_lt_of_ge hR0 hlt
    · simp at hj
    · simp at hj

/-- Reconstructed minimal double-coset permutation `permOfExpMatrix` for `exampleExpMatrix1` is
the identity `1234` (`1 : Equiv.Perm (Fin 4)`). -/
theorem permOfExpMatrix_exampleExpMatrix1 :
    permOfExpMatrix exampleRow1123 exampleCol1222
      exampleExpMatrix1 hasMarginals_exampleExpMatrix1 = 1 := by
  refine (eq_permOfExpMatrix_of_isMinimalDoubleCosetRep exampleRow1123 exampleCol1222
    hasMarginals_exampleExpMatrix1 ((TauCeti.permCoxeterSystem 4).isMinimalDoubleCosetRep_one _ _)
    (Matrix.ext fun i j ↦ ?_)).symm
  rw [expMatrixOfPerm_apply]
  simp only [Equiv.Perm.one_apply, exampleRow1123_apply, exampleCol1222_apply,
    exampleExpMatrix1_apply]
  fin_cases i <;> fin_cases j <;> decide

/-- Reconstructed minimal double-coset permutation `permOfExpMatrix` for `exampleExpMatrix2` is
`examplePerm2314` (`2314`). -/
theorem permOfExpMatrix_exampleExpMatrix2 :
    permOfExpMatrix exampleRow1123 exampleCol1222
      exampleExpMatrix2 hasMarginals_exampleExpMatrix2 = examplePerm2314 := by
  refine (eq_permOfExpMatrix_of_isMinimalDoubleCosetRep exampleRow1123 exampleCol1222
    hasMarginals_exampleExpMatrix2
    (isMinimalDoubleCosetRep_example1123 (by decide) (by decide) (by decide))
    (Matrix.ext fun i j ↦ ?_)).symm
  rw [expMatrixOfPerm_apply]
  simp only [Equiv.Perm.one_apply, exampleRow1123_apply, exampleCol1222_apply,
    examplePerm2314_apply, exampleExpMatrix2_apply]
  fin_cases i <;> fin_cases j <;> decide

/-- Reconstructed minimal double-coset permutation `permOfExpMatrix` for `exampleExpMatrix3` is
`examplePerm2341` (`2341`). -/
theorem permOfExpMatrix_exampleExpMatrix3 :
    permOfExpMatrix exampleRow1123 exampleCol1222
      exampleExpMatrix3 hasMarginals_exampleExpMatrix3 = examplePerm2341 := by
  refine (eq_permOfExpMatrix_of_isMinimalDoubleCosetRep exampleRow1123 exampleCol1222
    hasMarginals_exampleExpMatrix3
    (isMinimalDoubleCosetRep_example1123 (by decide) (by decide) (by decide))
    (Matrix.ext fun i j ↦ ?_)).symm
  rw [expMatrixOfPerm_apply]
  simp only [Equiv.Perm.one_apply, exampleRow1123_apply, exampleCol1222_apply,
    examplePerm2341_apply, exampleExpMatrix3_apply]
  fin_cases i <;> fin_cases j <;> decide

/-- Column index sequences `1222`, `2212`, `2221` (`![0, 1, 1, 1]`, `![1, 1, 0, 1]`,
`![1, 1, 1, 0]`) produced for the three exponent matrices in `𝒜_{1123, 1222}`. -/
theorem colSeqOfExpMatrix_example1123 :
    colSeqOfExpMatrix exampleRow1123 exampleCol1222 exampleExpMatrix1
        hasMarginals_exampleExpMatrix1 = ![0, 1, 1, 1] ∧
      colSeqOfExpMatrix exampleRow1123 exampleCol1222 exampleExpMatrix2
        hasMarginals_exampleExpMatrix2 = ![1, 1, 0, 1] ∧
      colSeqOfExpMatrix exampleRow1123 exampleCol1222 exampleExpMatrix3
        hasMarginals_exampleExpMatrix3 = ![1, 1, 1, 0] :=
  ⟨funext fun p ↦ by
      rw [← O_permOfExpMatrix_apply, permOfExpMatrix_exampleExpMatrix1]; fin_cases p <;> simp,
    funext fun p ↦ by
      rw [← O_permOfExpMatrix_apply, permOfExpMatrix_exampleExpMatrix2]; fin_cases p <;> simp,
    funext fun p ↦ by
      rw [← O_permOfExpMatrix_apply, permOfExpMatrix_exampleExpMatrix3]; fin_cases p <;> simp⟩

/-- Generalized-submatrix permutation monomial representations `(x_{1123, 1222})^{1234, w}` of the
three basis monomials of `𝒜_{1123, 1222}` for `w = 1234, 2314, 2341`. -/
theorem permMonomial_example1123_basis (R : Type*) [CommSemiring R] :
    permMonomial R exampleRow1123 exampleCol1222 1 1 = expMonomial R exampleExpMatrix1 ∧
      permMonomial R exampleRow1123 exampleCol1222 1 examplePerm2314 =
        expMonomial R exampleExpMatrix2 ∧
      permMonomial R exampleRow1123 exampleCol1222 1 examplePerm2341 =
        expMonomial R exampleExpMatrix3 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := permMonomial_permOfExpMatrix R exampleRow1123 exampleCol1222
      exampleExpMatrix1 hasMarginals_exampleExpMatrix1
    rwa [permOfExpMatrix_exampleExpMatrix1] at h
  · rw [← permOfExpMatrix_exampleExpMatrix2, permMonomial_permOfExpMatrix]
  · rw [← permOfExpMatrix_exampleExpMatrix3, permMonomial_permOfExpMatrix]

/-- Cumulative prefix-sum matrix `[[1, 2, 2], [1, 3, 3], [1, 4, 4]]` of `exampleExpMatrix1`. -/
theorem prefixSum_exampleExpMatrix1 :
    prefixSum exampleExpMatrix1 = Matrix.of ![![1, 2, 2], ![1, 3, 3], ![1, 4, 4]] := by
  ext i j; rw [prefixSum_apply]; fin_cases i <;> fin_cases j <;> decide

/-- Cumulative prefix-sum matrix `[[0, 2, 2], [1, 3, 3], [1, 4, 4]]` of `exampleExpMatrix2`. -/
theorem prefixSum_exampleExpMatrix2 :
    prefixSum exampleExpMatrix2 = Matrix.of ![![0, 2, 2], ![1, 3, 3], ![1, 4, 4]] := by
  ext i j; rw [prefixSum_apply]; fin_cases i <;> fin_cases j <;> decide

/-- Cumulative prefix-sum matrix `[[0, 2, 2], [0, 3, 3], [1, 4, 4]]` of `exampleExpMatrix3`. -/
theorem prefixSum_exampleExpMatrix3 :
    prefixSum exampleExpMatrix3 = Matrix.of ![![0, 2, 2], ![0, 3, 3], ![1, 4, 4]] := by
  ext i j; rw [prefixSum_apply]; fin_cases i <;> fin_cases j <;> decide

/-- Componentwise order chain `C_1^* ≥ C_2^* ≥ C_3^*` on cumulative prefix-sum matrices for
`𝒜_{1123, 1222}`. -/
theorem prefixSum_exampleExpMatrix_chain_le :
    (∀ i j : Fin 3, prefixSum exampleExpMatrix3 i j ≤ prefixSum exampleExpMatrix2 i j) ∧
      (∀ i j : Fin 3, prefixSum exampleExpMatrix2 i j ≤ prefixSum exampleExpMatrix1 i j) := by
  rw [prefixSum_exampleExpMatrix1, prefixSum_exampleExpMatrix2, prefixSum_exampleExpMatrix3]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩ <;> (fin_cases i <;> fin_cases j <;> decide)

/-- Adjacent transposition factorizations `2134 = 1234 · (1, 2)`, `2314 = 2134 · (2, 3)`, and
`2341 = 2314 · (3, 4)` in `Equiv.Perm (Fin 4)`. -/
theorem examplePerm_swap_steps :
    examplePerm2134 = (1 : Equiv.Perm (Fin 4)) * Equiv.swap 0 1 ∧
      examplePerm2314 = examplePerm2134 * Equiv.swap 1 2 ∧
      examplePerm2341 = examplePerm2314 * Equiv.swap 2 3 := by
  refine ⟨by simp [examplePerm2134], ?_, ?_⟩ <;> (ext k; fin_cases k <;> decide)

/-- Strict strong Bruhat chain `1234 < 2134 < 2314 < 2341` in `Equiv.Perm (Fin 4)`. -/
theorem examplePerm_bruhatLT_chain :
    (TauCeti.permCoxeterSystem 4).BruhatLT 1 examplePerm2134 ∧
      (TauCeti.permCoxeterSystem 4).BruhatLT examplePerm2134 examplePerm2314 ∧
      (TauCeti.permCoxeterSystem 4).BruhatLT examplePerm2314 examplePerm2341 := by
  obtain ⟨hs1, hs2, hs3⟩ := examplePerm_swap_steps
  have hb1 : (TauCeti.permCoxeterSystem 4).BruhatStep 1 examplePerm2134 :=
    Equiv.Perm.bruhatStep_permCoxeterSystem_iff.mpr ⟨0, 1, by decide, by decide, hs1⟩
  have hb2 : (TauCeti.permCoxeterSystem 4).BruhatStep examplePerm2134 examplePerm2314 :=
    Equiv.Perm.bruhatStep_permCoxeterSystem_iff.mpr ⟨1, 2, by decide, by decide, hs2⟩
  have hb3 : (TauCeti.permCoxeterSystem 4).BruhatStep examplePerm2314 examplePerm2341 :=
    Equiv.Perm.bruhatStep_permCoxeterSystem_iff.mpr ⟨2, 3, by decide, by decide, hs3⟩
  exact ⟨(TauCeti.permCoxeterSystem 4).bruhatLT_iff.mpr ⟨hb1.bruhatLE, by decide⟩,
    (TauCeti.permCoxeterSystem 4).bruhatLT_iff.mpr ⟨hb2.bruhatLE, by decide⟩,
    (TauCeti.permCoxeterSystem 4).bruhatLT_iff.mpr ⟨hb3.bruhatLE, by decide⟩⟩

/-- Total nonnegativity order chain `(x_{1123, 1222})^{1234, 2341} ≤_T
(x_{1123, 1222})^{1234, 2314} ≤_T (x_{1123, 1222})^{1234, 1234}` on the basis monomials of
`𝒜_{1123, 1222}`. -/
theorem example1123_monomialTNNLE_chain :
    MonomialTNNLE (permMonomial ℤ exampleRow1123 exampleCol1222 1 examplePerm2341)
        (permMonomial ℤ exampleRow1123 exampleCol1222 1 examplePerm2314) ∧
      MonomialTNNLE (permMonomial ℤ exampleRow1123 exampleCol1222 1 examplePerm2314)
        (permMonomial ℤ exampleRow1123 exampleCol1222 1 1) := by
  obtain ⟨hb1, hb2, hb3⟩ := examplePerm_bruhatLT_chain
  exact ⟨monomialTNNLE_permMonomial_of_bruhatLE _ _
      (((TauCeti.permCoxeterSystem 4).bruhatLT_iff.mp hb3).1),
    monomialTNNLE_permMonomial_of_bruhatLE _ _
      ((((TauCeti.permCoxeterSystem 4).bruhatLT_iff.mp hb1).1).trans
        (((TauCeti.permCoxeterSystem 4).bruhatLT_iff.mp hb2).1))⟩

/-- Repaired first telescoping step on `𝒜_{1123, 1222}`:
`(x_{1123, 1222})^{1234, 1234} - (x_{1123, 1222})^{1234, 2134}` equals the degenerate repeated-row
`2 × 2` generalized minor on rows `[0, 0]` and columns `[0, 1]` times `X (1, 1) * X (2, 1)`, which
vanishes identically. -/
theorem permMonomial_example1123_one_sub_2134 :
    permMonomial ℤ exampleRow1123 exampleCol1222 1 1 -
        permMonomial ℤ exampleRow1123 exampleCol1222 1 examplePerm2134 =
      ((indeterminateMatrix ℤ 3).submatrix ![0, 0] ![0, 1]).det *
        MvPolynomial.X (1, 1) * MvPolynomial.X (2, 1) ∧
    ((indeterminateMatrix ℤ 3).submatrix ![0, 0] ![0, 1]).det *
      (MvPolynomial.X ((1 : Fin 3), (1 : Fin 3)) : MvPolynomial (Fin 3 × Fin 3) ℤ) *
      MvPolynomial.X (2, 1) = 0 := by
  have hzero : ((indeterminateMatrix ℤ 3).submatrix ![0, 0] ![0, 1]).det *
      (MvPolynomial.X ((1 : Fin 3), (1 : Fin 3)) : MvPolynomial (Fin 3 × Fin 3) ℤ) *
      MvPolynomial.X (2, 1) = 0 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, indeterminateMatrix_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  refine ⟨?_, hzero⟩
  rw [hzero, examplePerm_swap_steps.1]
  exact permMonomial_sub_mul_swap_eq_zero exampleRow1123 exampleCol1222 1
    (show (0 : Fin 4) < 1 by decide) (Or.inl (by simp))

/-- Repaired minor-monomial decomposition of
`(x_{1123, 1222})^{1234, 1234} - (x_{1123, 1222})^{1234, 2314}` as
`x_{1,2} det(x_{{1,2}, {1,2}}) x_{3,2}` in `0`-indexed `Fin 3` coordinates. -/
theorem permMonomial_example1123_one_sub_2314 :
    permMonomial ℤ exampleRow1123 exampleCol1222 1 1 -
        permMonomial ℤ exampleRow1123 exampleCol1222 1 examplePerm2314 =
      MvPolynomial.X (0, 1) * ((indeterminateMatrix ℤ 3).submatrix ![0, 1] ![0, 1]).det *
        MvPolynomial.X (2, 1) := by
  obtain ⟨h1, h2, _⟩ := permMonomial_example1123_basis ℤ
  rw [h1, h2, expMonomial_exampleExpMatrix1, expMonomial_exampleExpMatrix2, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, indeterminateMatrix_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]; ring

/-- Minor-monomial decomposition of
`(x_{1123, 1222})^{1234, 2314} - (x_{1123, 1222})^{1234, 2341}` as
`x_{1,2}^2 det(x_{{2,3}, {1,2}})` in `0`-indexed `Fin 3` coordinates. -/
theorem permMonomial_example1123_2314_sub_2341 :
    permMonomial ℤ exampleRow1123 exampleCol1222 1 examplePerm2314 -
        permMonomial ℤ exampleRow1123 exampleCol1222 1 examplePerm2341 =
      MvPolynomial.X (0, 1) ^ 2 * ((indeterminateMatrix ℤ 3).submatrix ![1, 2] ![0, 1]).det := by
  obtain ⟨_, h2, h3⟩ := permMonomial_example1123_basis ℤ
  rw [h2, h3, expMonomial_exampleExpMatrix2, expMonomial_exampleExpMatrix3, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, indeterminateMatrix_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]; ring

/-- Counterexample on a totally positive `3 × 3` matrix witnessing that replacing the repeated-row
entry `x_{1,2}` by `x_{2,2}` in the first `2 × 2` determinant of the `(1234, 2314)` decomposition
changes the polynomial value on `TP_3`. -/
theorem erratum_example1123_minor_decomp_ne_displayed :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.IsTotallyPositive ∧
      evalMatrix A
          (permMonomial ℤ exampleRow1123 exampleCol1222 1 1 -
            permMonomial ℤ exampleRow1123 exampleCol1222 1 examplePerm2314) ≠
        evalMatrix A
          ((MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
              MvPolynomial.X (0, 1) * MvPolynomial.X (0, 0)) *
              MvPolynomial.X (1, 1) * MvPolynomial.X (2, 1) +
            MvPolynomial.X (0, 1) *
              ((indeterminateMatrix ℤ 3).submatrix ![0, 1] ![0, 1]).det *
              MvPolynomial.X (2, 1)) := by
  let x : Fin 3 → ℝ := fun i ↦ (i.val : ℝ) + 1
  have hx : StrictMono x := fun i j hij ↦ by
    dsimp only [x]; have hlt : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij; linarith
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ Real.exp (x i * x j)
  refine ⟨A, Matrix.isTotallyPositive_exp_mul hx hx, ?_⟩
  rw [permMonomial_example1123_one_sub_2314, map_add]; intro heq
  have herr_zero :
      evalMatrix (R := ℤ) A
        ((MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
            MvPolynomial.X (0, 1) * MvPolynomial.X (0, 0)) *
            MvPolynomial.X (1, 1) * MvPolynomial.X (2, 1)) = 0 := by linarith
  simp only [map_mul, map_sub, evalMatrix_X] at herr_zero
  have h00 : 0 < A 0 0 := by dsimp [A]; positivity
  have h11 : 0 < A 1 1 := by dsimp [A]; positivity
  have h21 : 0 < A 2 1 := by dsimp [A]; positivity
  have hdiff : 0 < A 1 1 - A 0 1 := by
    have hlt : A 0 1 < A 1 1 := by dsimp [A, x]; exact Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hfactor : (A 0 0 * A 1 1 - A 0 1 * A 0 0) * A 1 1 * A 2 1 =
      A 0 0 * (A 1 1 - A 0 1) * A 1 1 * A 2 1 := by ring
  rw [hfactor] at herr_zero
  have hpos : 0 < A 0 0 * (A 1 1 - A 0 1) * A 1 1 * A 2 1 :=
    mul_pos (mul_pos (mul_pos h00 hdiff) h11) h21
  linarith

end Papers.arxiv_2406_00963
