module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald M. Davis, W. Stephen Wilson, "The
   cohomology of the connective spectra for {K}-theory revisited", arXiv:2401.06615,
   https://arxiv.org/abs/2401.06615. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06615.BSpinModel

/-!
# $H^*(BSpin^c)$ Polynomial Model, Thom $E_1$-Module, and Injectivity for $H^*(bu)$

Formalizes $I_{BSpin^c} = \langle w_1, \mathcal{A} \cdot w_3 \rangle \subseteq
\Lambda_{\mathbb{F}_2}$, the Thom $\mathcal{A}//E_1$-module $U \cdot H^*(BSpin^c)$, the
polynomial model $H^*(BSpin^c) \cong \mathbb{F}_2[w_i : i = 2 \text{ or } i \ge 4,\, i \ne
2^n + 1]$ with $w_2 \ne 0$, Thom-order compatibility, and linear independence of the Davis–Wilson
basis elements in $H^*(bu) = \mathcal{A}//E_1$.

## Main declarations

- **Ideal & Thom module**: `bspincGen`, `bspincRelIdeal`, `bspincDecompPoly`,
  `bspincRelIdeal_eq_span_bspincGen`, `bspincThomSubmodule`, `bspincThom`, `bspincThomMk`,
  `bspincThomClass`, `steenrodQ0_smul_bspincThomClass`, `steenrodQ1_smul_bspincThomClass`,
  `buToBSpincThom`.
- **Polynomial model & $H^*(bu)$**: `BSpincIndex`, `bspincCoeffMap`, `bspincAlgEquiv`,
  `bspinc_w2_ne_zero`, `bspincNormLift`, `thomMonoLT_bspincNorm`, `bspincNormMap`, `buIndex`,
  `linearIndependent_buToBSpincThom`, `buBasis_linearIndependent`, `buBasis_ne_zero`.

## Source correspondence

`final.tex:353-357, 783-795` (`arXiv:2401.06615`, NYJM 30 (2024),
513–520): Theorem `\label{main}` (`buIndex`, `buBasis_linearIndependent`, `buBasis_ne_zero`) and
Section `\label{bu}` (`bspincRelIdeal`, `bspincThom`, `buToBSpincThom`, `bspincAlgEquiv`,
`bspinc_w2_ne_zero`).

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2401_06615
open AlgebraicTopology PaperLib.AlgebraicTopology MvPolynomial DirectSum
open scoped AlgebraicTopology

/-! ### Part 1: Steenrod-Closed Ideal for $BSpin^c$ and Iterated Generators -/

private lemma mem_ideal_span_symmSteenrodSq' {S : Set (TauCeti.SymmetricFunction (ZMod 2))}
    (hS : ∀ a : ℕ, ∀ s ∈ S, symmSteenrodSq a s ∈ Ideal.span S) :
    ∀ a : ℕ, ∀ x ∈ Ideal.span S, symmSteenrodSq a x ∈ Ideal.span S := by
  intro a x hx; revert a; induction hx using Submodule.span_induction with
  | mem s hs => exact fun a ↦ hS a s hs
  | zero => intro _; simp only [map_zero]; exact Ideal.zero_mem _
  | add x y _ _ hx hy => intro a; rw [map_add]; exact Ideal.add_mem _ (hx a) (hy a)
  | smul _ x _ hx =>
    intro a; rw [smul_eq_mul, symmSteenrodSq_mul]
    exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (hx (a - i))

/-- Iterated Steenrod classes $v_n = \mathrm{Sq}^{(2^n, \dots, 4, 2)}(w_3)$ in
$\Lambda_{\mathbb{F}_2}$. -/
def bspincGen : ℕ → TauCeti.SymmetricFunction (ZMod 2)
  | 0 => symmW 3 | n + 1 => symmSteenrodSq (2 ^ (n + 1)) (bspincGen n)
/-- Base value `bspincGen 0 = symmW 3`. -/
@[simp, grind =] theorem bspincGen_zero : bspincGen 0 = symmW 3 := by rw [bspincGen]
/-- Recursive step `bspincGen (n + 1) = symmSteenrodSq (2 ^ (n + 1)) (bspincGen n)`. -/
@[simp, grind =] theorem bspincGen_succ (n : ℕ) :
    bspincGen (n + 1) = symmSteenrodSq (2 ^ (n + 1)) (bspincGen n) := by rw [bspincGen]
/-- Definitional unfolding of `bspincGen`. -/
lemma bspincGen_def (n : ℕ) : bspincGen n = match n with
    | 0 => symmW 3 | k + 1 => symmSteenrodSq (2 ^ (k + 1)) (bspincGen k) := by cases n <;> simp
/-- `bspincGen n` is Thom-homogeneous of weight $2^{n+1} + 1$. -/
@[simp] theorem isThomHomogeneous_bspincGen (n : ℕ) :
    IsThomHomogeneous (2 ^ (n + 1) + 1) (bspincGen n) := by
  induction n with | zero => simp | succ n ih =>
    rw [bspincGen_succ, show 2 ^ (n + 1 + 1) + 1 = (2 ^ (n + 1) + 1) + 2 ^ (n + 1) by ring]
    exact isThomHomogeneous_symmSteenrodSq _ ih

/-- Relation ideal $\langle w_1, \mathcal{A} \cdot w_3 \rangle \subseteq \Lambda_{\mathbb{F}_2}$
defining $H^*(BSpin^c)$. -/
def bspincRelIdeal : Ideal (TauCeti.SymmetricFunction (ZMod 2)) := Ideal.span (Set.insert (symmW 1)
  (Set.range fun θ : ModTwoSteenrodAlgebra ↦ symmModTwoSteenrodHom θ (symmW 3)))
/-- Definitional unfolding of `bspincRelIdeal`. -/
lemma bspincRelIdeal_def : bspincRelIdeal = Ideal.span (Set.insert (symmW 1) (Set.range fun
    θ : ModTwoSteenrodAlgebra ↦ symmModTwoSteenrodHom θ (symmW 3))) := by rw [bspincRelIdeal]
/-- `bspincRelIdeal` is closed under all Steenrod operations `symmSteenrodSq a`. -/
theorem symmSteenrodSq_mem_bspincRelIdeal (a : ℕ) {x : TauCeti.SymmetricFunction (ZMod 2)}
    (hx : x ∈ bspincRelIdeal) : symmSteenrodSq a x ∈ bspincRelIdeal := by
  rw [bspincRelIdeal_def] at hx ⊢
  refine mem_ideal_span_symmSteenrodSq' (fun b s hs ↦ ?_) a x hx
  rcases hs with rfl | ⟨θ, rfl⟩
  · rcases lt_trichotomy b 1 with hb0 | rfl | hb1
    · rw [show b = 0 by omega, symmSteenrodSq_zero_apply]; exact Ideal.subset_span (Or.inl rfl)
    · rw [symmSteenrodSq_symmW_self]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl))
    · rw [symmSteenrodSq_symmW_gt hb1]; exact Ideal.zero_mem _
  · rw [← symmModTwoSteenrodHom_steenrodSqGen, ← mul_apply_eq_comp, ← map_mul]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨steenrodSqGen b * θ, rfl⟩)
/-- `symmW 1 ∈ bspincRelIdeal`. -/
theorem symmW_one_mem_bspincRelIdeal : symmW 1 ∈ bspincRelIdeal :=
  bspincRelIdeal_def ▸ Ideal.subset_span (Set.mem_insert _ _)
/-- `symmW 3 ∈ bspincRelIdeal`. -/
theorem symmW_three_mem_bspincRelIdeal : symmW 3 ∈ bspincRelIdeal :=
  bspincRelIdeal_def ▸ Ideal.subset_span (Set.mem_insert_of_mem _ ⟨1, by simp⟩)
/-- `bspincGen n ∈ bspincRelIdeal` for all `n : ℕ`. -/
theorem bspincGen_mem_bspincRelIdeal (n : ℕ) : bspincGen n ∈ bspincRelIdeal := by
  induction n with
  | zero => simpa using symmW_three_mem_bspincRelIdeal
  | succ n ih => simpa using symmSteenrodSq_mem_bspincRelIdeal (2 ^ (n + 1)) ih
/-- `bsoRelIdeal ≤ bspincRelIdeal`. -/
theorem bsoRelIdeal_le_bspincRelIdeal : bsoRelIdeal ≤ bspincRelIdeal := by
  rw [bsoRelIdeal_def, Ideal.span_le, Set.singleton_subset_iff]; exact symmW_one_mem_bspincRelIdeal

/-! ### Part 2: Thom $\mathcal{A}//E_1$-Module $U \cdot H^*(BSpin^c)$ -/

/-- Steenrod submodule $U \cdot I_{BSpin^c} \subseteq \mathrm{SymmetricThom}$. -/
def bspincThomSubmodule : Submodule ModTwoSteenrodAlgebra SymmetricThom :=
  thomIdealSubmodule bspincRelIdeal fun a _ hx ↦ symmSteenrodSq_mem_bspincRelIdeal a hx
/-- Definitional unfolding of `bspincThomSubmodule`. -/
lemma bspincThomSubmodule_def : bspincThomSubmodule = thomIdealSubmodule bspincRelIdeal
    fun a _ hx ↦ symmSteenrodSq_mem_bspincRelIdeal a hx := by rw [bspincThomSubmodule]
/-- Quotient Thom $\mathcal{A}$-module $U \cdot H^*(BSpin^c)$. -/
abbrev bspincThom : Type := SymmetricThom ⧸ bspincThomSubmodule
/-- Quotient projection `SymmetricThom →ₗ[ModTwoSteenrodAlgebra] bspincThom`. -/
def bspincThomMk : SymmetricThom →ₗ[ModTwoSteenrodAlgebra] bspincThom := bspincThomSubmodule.mkQ
/-- Definitional unfolding of `bspincThomMk`. -/
lemma bspincThomMk_def : bspincThomMk = bspincThomSubmodule.mkQ := by rw [bspincThomMk]
/-- The Thom class $U \in U \cdot H^*(BSpin^c)$. -/
def bspincThomClass : bspincThom := bspincThomMk thomClass
/-- Definitional unfolding of `bspincThomClass`. -/
lemma bspincThomClass_def : bspincThomClass = bspincThomMk thomClass := by rw [bspincThomClass]
/-- Vanishing criterion in `bspincThom`: `bspincThomMk u = 0 ↔ u.toSymm ∈ bspincRelIdeal`. -/
@[simp, grind =] theorem bspincThomMk_eq_zero_iff {u : SymmetricThom} :
    bspincThomMk u = 0 ↔ u.toSymm ∈ bspincRelIdeal := by
  rw [bspincThomMk_def, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    bspincThomSubmodule_def, mem_thomIdealSubmodule_iff]
/-- $Q_0 \cdot U = \mathrm{Sq}^1 \cdot U = 0$ in $U \cdot H^*(BSpin^c)$. -/
@[simp] theorem steenrodQ0_smul_bspincThomClass : steenrodQ0 • bspincThomClass = 0 := by
  rw [steenrodQ0_def, bspincThomClass_def, ← map_smul, bspincThomMk_eq_zero_iff,
    smul_symmetricThom_eq, thomModTwoSteenrodHom_steenrodSqGen, thomSq_thomClass_eq,
    toSymm_thomMul, toSymm_thomClass, mul_one]; exact symmW_one_mem_bspincRelIdeal
/-- $Q_1 \cdot U = 0$ in $U \cdot H^*(BSpin^c)$. -/
@[simp] theorem steenrodQ1_smul_bspincThomClass : steenrodQ1 • bspincThomClass = 0 := by
  have h12 : steenrodSqGen 1 • (steenrodSqGen 2 • bspincThomClass) = 0 := by
    rw [bspincThomClass_def, ← map_smul, ← map_smul, bspincThomMk_eq_zero_iff,
      smul_symmetricThom_eq, smul_symmetricThom_eq, thomModTwoSteenrodHom_steenrodSqGen,
      thomModTwoSteenrodHom_steenrodSqGen, thomSq_thomClass_eq, thomSq_thomMul_thomClass,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [toSymm_add, toSymm_thomMul, toSymm_thomClass, mul_one, tsub_zero,
      Nat.sub_self, symmW_zero, one_mul, symmSteenrodSq_zero_apply]
    rw [show symmSteenrodSq 1 (symmW 2) = symmW 1 * symmW 2 + symmW 3 by
      simpa [symmW_def] using symmSteenrodSq_one_w2, ← add_assoc, zmod2_add_self, zero_add]
    exact symmW_three_mem_bspincRelIdeal
  rw [steenrodQ1_def, add_smul, mul_smul, mul_smul, h12, ← steenrodQ0_def,
    steenrodQ0_smul_bspincThomClass, smul_zero, add_zero]
/-- $\mathcal{A}$-linear map $\mathcal{A}//E_1 \to U \cdot H^*(BSpin^c)$ sending $[1] \mapsto U$. -/
def buToBSpincThom : e1Quot →ₗ[ModTwoSteenrodAlgebra] bspincThom :=
  steenrodHopfQuotDescend bspincThomClass fun _ hb hbAug ↦ smul_eq_zero_of_mem_steenrodSubalgE1
    steenrodQ0_smul_bspincThomClass steenrodQ1_smul_bspincThomClass hb hbAug
/-- `buToBSpincThom` sends `steenrodHopfQuotMap steenrodSubalgE1 θ` to `θ • bspincThomClass`. -/
@[simp, grind =] theorem buToBSpincThom_mk (θ : ModTwoSteenrodAlgebra) :
    buToBSpincThom (steenrodHopfQuotMap steenrodSubalgE1 θ) = θ • bspincThomClass := by
  rw [buToBSpincThom, steenrodHopfQuotDescend_mk]

/-! ### Part 3: Decomposability and Ideal Presentation for $H^*(BSpin^c)$ -/

private lemma mv_as_sum_monomial_one' {σ : Type*} (p : MvPolynomial σ (ZMod 2)) :
    p = ∑ μ ∈ p.support, MvPolynomial.monomial μ (1 : ZMod 2) := by
  conv_lhs => rw [MvPolynomial.as_sum (p := p)]
  exact Finset.sum_congr rfl fun μ hμ ↦ by rw [(by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1)
    (p.coeff μ) |>.resolve_left (MvPolynomial.mem_support_iff.mp hμ)]

private lemma symm_monomial_eq_symmW_mul' {ν : ℕ →₀ ℕ} {s : ℕ} (hs : ν s ≠ 0) :
    symmToMv.symm (MvPolynomial.monomial ν (1 : ZMod 2)) =
      symmW (s + 1) * symmToMv.symm (MvPolynomial.monomial (ν - Finsupp.single s 1) 1) := by
  apply symmToMv.injective; rw [AlgEquiv.apply_symm_apply, map_mul, symmToMv_symmW_succ,
    AlgEquiv.apply_symm_apply, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  congr 2; ext t; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  by_cases h : s = t <;> [subst h; simp [h]]
  simp only [↓reduceIte]; have := Nat.pos_of_ne_zero hs; omega

private lemma isThomHomogeneous_symm_monomial' (μ : ℕ →₀ ℕ) :
    IsThomHomogeneous (thomWeight μ) (symmToMv.symm (MvPolynomial.monomial μ (1 : ZMod 2))) := by
  classical
  rw [isThomHomogeneous_iff, AlgEquiv.apply_symm_apply, MvPolynomial.support_monomial,
    ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero]
  exact fun _ hρ ↦ by rw [Finset.mem_singleton.mp hρ]

/-- Decomposable remainder `bspincDecompPoly n` with `symmToMv (bspincGen n) = X _ + ...`. -/
def bspincDecompPoly (n : ℕ) : MvPolynomial ℕ (ZMod 2) :=
  symmToMv (bspincGen n) - MvPolynomial.X (2 ^ (n + 1))
/-- Definitional unfolding of `bspincDecompPoly`. -/
lemma bspincDecompPoly_def (n : ℕ) : bspincDecompPoly n =
    symmToMv (bspincGen n) - MvPolynomial.X (2 ^ (n + 1)) := by rw [bspincDecompPoly]
/-- Exact splitting `symmToMv (bspincGen n) = MvPolynomial.X (2 ^ (n + 1)) + ...`. -/
theorem symmToMv_bspincGen (n : ℕ) :
    symmToMv (bspincGen n) = MvPolynomial.X (2 ^ (n + 1)) + bspincDecompPoly n := by
  rw [bspincDecompPoly_def, add_sub_cancel]
/-- Every monomial in `bspincDecompPoly n` has Thom weight $2^{n+1} + 1$. -/
theorem isThomHomogeneous_bspincDecompPoly (n : ℕ) :
    IsThomHomogeneous (2 ^ (n + 1) + 1) (symmToMv.symm (bspincDecompPoly n)) := by
  rw [bspincDecompPoly_def, map_sub, AlgEquiv.symm_apply_apply, symmToMv_symm_X]
  exact (isThomHomogeneous_bspincGen n).sub (isThomHomogeneous_symmW _)
/-- Every monomial `μ ∈ (bspincDecompPoly n).support` has `thomWeight μ = 2 ^ (n + 1) + 1`. -/
theorem thomWeight_of_mem_bspincDecompPoly (n : ℕ) {μ : ℕ →₀ ℕ}
    (hμ : μ ∈ (bspincDecompPoly n).support) : thomWeight μ = 2 ^ (n + 1) + 1 := by
  have h := (isThomHomogeneous_iff _ _).mp (isThomHomogeneous_bspincDecompPoly n)
  rw [AlgEquiv.apply_symm_apply] at h; exact h μ hμ

private lemma two_le_deg_of_mul_pos' {d₁ d₂ : ℕ} {x y : TauCeti.SymmetricFunction (ZMod 2)}
    (hx : IsThomHomogeneous d₁ x) (hy : IsThomHomogeneous d₂ y) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    ∀ μ ∈ (symmToMv (x * y)).support, 2 ≤ μ.sum (fun _ k ↦ k) := by
  classical
  have h1 : ∀ {ν : ℕ →₀ ℕ}, ν ≠ 0 → 1 ≤ ν.sum (fun _ k ↦ k) := fun hν ↦ by
    obtain ⟨r, hr⟩ := DFunLike.ne_iff.mp hν
    exact le_trans (Nat.pos_of_ne_zero hr)
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hr))
  intro μ hμ; rw [map_mul] at hμ
  obtain ⟨μ₁, hμ₁, μ₂, hμ₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hμ)
  have hne : ∀ {d z ν}, 0 < d → IsThomHomogeneous d z → ν ∈ (symmToMv z).support → ν ≠ 0 :=
    fun {d z ν} hd hz hν h0 ↦ by
      have := (isThomHomogeneous_iff d z).mp hz ν hν; rw [h0, thomWeight_zero] at this; omega
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  exact add_le_add (h1 (hne hd₁ hx hμ₁)) (h1 (hne hd₂ hy hμ₂))

private lemma bspincDecompPoly_props (n : ℕ) :
    (∀ μ ∈ (bspincDecompPoly n).support, ∀ r, μ r ≠ 0 → r < 2 ^ (n + 1)) ∧
    (∀ μ ∈ (bspincDecompPoly n).support, 2 ≤ μ.sum (fun _ k ↦ k)) := by
  classical
  induction n with
  | zero => simp [bspincDecompPoly_def, symmToMv_symmW_succ]
  | succ n ih =>
    have hgn : bspincGen n = symmW (2 ^ (n + 1) + 1) + symmToMv.symm (bspincDecompPoly n) :=
      symmToMv.injective (by rw [map_add, symmToMv_bspincGen, symmToMv_symmW_succ,
        AlgEquiv.apply_symm_apply])
    have hsplit : bspincDecompPoly (n + 1) = (∑ t ∈ Finset.range (2 ^ (n + 1)),
        symmToMv (symmW (2 ^ (n + 1) - t) * symmW (2 ^ (n + 1) + 1 + t))) +
        symmToMv (symmSteenrodSq (2 ^ (n + 1)) (symmToMv.symm (bspincDecompPoly n))) := by
      rw [bspincDecompPoly_def, bspincGen_succ, hgn, map_add, map_add,
        symmSteenrodSq_two_pow_w_two_pow_add_one, map_add, symmToMv_symmW_succ, add_assoc,
        add_sub_cancel_left, map_sum]
    refine ⟨fun μ hμ r hr ↦ ?_, fun μ hμ ↦ ?_⟩ <;> rw [hsplit] at hμ <;>
      rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with h | h
    · obtain ⟨t, ht, hμt⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum h)
      have ht_lt := Finset.mem_range.mp ht
      rw [map_mul, symmToMv_symmW_of_pos (by omega), symmToMv_symmW_of_pos (by omega),
        MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
        MvPolynomial.support_monomial, ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero,
        Finset.mem_singleton] at hμt
      subst hμt; rw [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Finsupp.single_apply]
        at hr; split_ifs at hr <;> omega
    · have hb : ∀ ν ∈ (symmToMv (symmToMv.symm (bspincDecompPoly n))).support,
          ∀ s, ν s ≠ 0 → s + 1 ≤ 2 ^ (n + 1) := by
        rw [AlgEquiv.apply_symm_apply]; exact fun ν hν s hs ↦ Nat.succ_le_of_lt (ih.1 ν hν s hs)
      have hlt := vars_lt_two_mul_of_symmSteenrodSq (2 ^ (n + 1)) hb μ h r hr
      rw [show 2 * 2 ^ (n + 1) = 2 ^ (n + 1 + 1) by ring] at hlt; omega
    · obtain ⟨t, ht, hμt⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum h)
      have ht_lt := Finset.mem_range.mp ht; exact two_le_deg_of_mul_pos'
        (isThomHomogeneous_symmW _) (isThomHomogeneous_symmW _) (by omega) (by omega) μ hμt
    · conv_lhs at h => rw [mv_as_sum_monomial_one' (bspincDecompPoly n)]
      rw [map_sum, map_sum, map_sum] at h
      obtain ⟨ν, hν, hμν⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum h)
      obtain ⟨s, hs⟩ : ∃ s, ν s ≠ 0 := by
        by_contra hnone; push Not at hnone
        exact absurd (ih.2 ν hν) (by rw [(Finsupp.ext hnone : ν = 0)]; simp)
      have htail_ne : ν - Finsupp.single s 1 ≠ 0 := fun h0 ↦ by
        have hle t : ν t ≤ (Finsupp.single s 1) t :=
          Nat.sub_eq_zero_iff_le.mp (DFunLike.congr_fun h0 t)
        have : ν.sum (fun _ k ↦ k) ≤ 1 := by
          rw [Finsupp.sum, Finset.sum_eq_single s (fun t _ hts ↦ by simpa [hts] using hle t)
            (fun hns ↦ absurd (Finsupp.mem_support_iff.mpr hs) hns)]
          simpa using hle s
        have := ih.2 ν hν; omega
      have htw_pos : 0 < thomWeight (ν - Finsupp.single s 1) :=
        Nat.pos_of_ne_zero (mt (thomWeight_eq_zero_iff _).mp htail_ne)
      rw [symm_monomial_eq_symmW_mul' hs, symmSteenrodSq_mul, map_sum] at hμν
      obtain ⟨i, _, hμi⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hμν)
      exact two_le_deg_of_mul_pos'
        (isThomHomogeneous_symmSteenrodSq i (isThomHomogeneous_symmW (s + 1)))
        (isThomHomogeneous_symmSteenrodSq (2 ^ (n + 1) - i) (isThomHomogeneous_symm_monomial' _))
        (by omega) (by omega) μ hμi

/-- Every variable `r` occurring in `bspincDecompPoly n` satisfies `r < 2 ^ (n + 1)`. -/
theorem vars_lt_bspincDecompPoly (n : ℕ) :
    ∀ μ ∈ (bspincDecompPoly n).support, ∀ r, μ r ≠ 0 → r < 2 ^ (n + 1) :=
  (bspincDecompPoly_props n).1
/-- Every monomial in `bspincDecompPoly n` is decomposable (`μ.sum (fun _ k ↦ k) ≥ 2`). -/
theorem two_le_deg_bspincDecompPoly (n : ℕ) :
    ∀ μ ∈ (bspincDecompPoly n).support, 2 ≤ μ.sum (fun _ k ↦ k) :=
  (bspincDecompPoly_props n).2

private def symmSteenrodWord' :
    List ℕ → TauCeti.SymmetricFunction (ZMod 2) → TauCeti.SymmetricFunction (ZMod 2)
  | [], x => x | a :: L', x => symmSteenrodSq a (symmSteenrodWord' L' x)

private lemma symmSteenrodWord'_append (A B : List ℕ) (x : TauCeti.SymmetricFunction (ZMod 2)) :
    symmSteenrodWord' (A ++ B) x = symmSteenrodWord' A (symmSteenrodWord' B x) := by
  induction A <;> simp [symmSteenrodWord', *]

private lemma symmSteenrodWord'_mul_self (L : List ℕ) (x : TauCeti.SymmetricFunction (ZMod 2)) :
    symmSteenrodWord' L (x * x) = if ∀ b ∈ L, Even b then
      symmSteenrodWord' (L.map (· / 2)) x * symmSteenrodWord' (L.map (· / 2)) x else 0 := by
  classical
  induction L with | nil => simp [symmSteenrodWord'] | cons a L' ih =>
    rw [symmSteenrodWord', ih]; by_cases hL' : ∀ b ∈ L', Even b
    · by_cases ha : Even a
      · rw [ite_eq_left hL', ite_eq_left fun b hb ↦ (List.mem_cons.mp hb).elim (· ▸ ha) (hL' b),
          symmSteenrodSq_mul_self, ite_eq_left ha]; rfl
      · rw [ite_eq_left hL', ite_eq_right fun h ↦ ha (h a List.mem_cons_self),
          symmSteenrodSq_mul_self, ite_eq_right ha]
    · rw [ite_eq_right hL', ite_eq_right fun h ↦ hL' fun b hb ↦ h b (List.mem_cons_of_mem a hb),
        map_zero]

private def dyadicSuffix2 : ℕ → List ℕ | 0 => [] | m + 1 => 2 ^ (m + 1) :: dyadicSuffix2 m

private lemma dyadicSuffix2_admissible (m : ℕ) : IsAdmissibleMultiIndex 2 (dyadicSuffix2 m) := by
  induction m with | zero => exact isAdmissibleMultiIndex_nil 2 | succ m ih =>
    cases m with
    | zero =>
      exact (isAdmissibleMultiIndex_singleton_iff 2 2).mpr ⟨by decide, isAdmissibleMod_two 2⟩
    | succ k => exact (isAdmissibleMultiIndex_cons_cons_iff 2 _ _ _).mpr ⟨Nat.two_pow_pos _,
        isAdmissibleMod_two _, by rw [isAdmissibleStep_iff]; exact le_of_eq (pow_succ' 2 _).symm,
        ih⟩

private lemma bspincGen_eq_symmSteenrodWord (m : ℕ) :
    bspincGen m = symmSteenrodWord' (dyadicSuffix2 m) (symmW 3) := by
  induction m <;> simp [bspincGen, dyadicSuffix2, symmSteenrodWord', *]

private def splitRevDyadic2 : ℕ → List ℕ → Option (List ℕ × ℕ × ℕ)
  | _, [] => none
  | k, a :: R => if a = 2 ^ (k + 1) then splitRevDyadic2 (k + 1) R else some (R, a, k)

private lemma splitRevDyadic2_spec (k : ℕ) (R : List ℕ) :
    match splitRevDyadic2 k R with
    | none => R.reverse ++ dyadicSuffix2 k = dyadicSuffix2 (R.length + k)
    | some (R', a, m) =>
        R.reverse ++ dyadicSuffix2 k = R'.reverse ++ a :: dyadicSuffix2 m ∧ a ≠ 2 ^ (m + 1) := by
  induction R generalizing k with | nil => simp [splitRevDyadic2] | cons a R ih =>
    simp only [splitRevDyadic2]; split_ifs with ha
    · subst ha; have ih' := ih (k + 1); cases h : splitRevDyadic2 (k + 1) R with
      | none => rw [h] at ih'; simpa [dyadicSuffix2, Nat.add_assoc, Nat.add_comm 1 k] using ih'
      | some v =>
        rcases v with ⟨R', b, m⟩; rw [h] at ih'; simpa [dyadicSuffix2, List.append_assoc] using ih'
    · exact ⟨by simp, ha⟩

private lemma isAdmissible_half_of_even' {L : List ℕ} (hL : IsAdmissibleMultiIndex 2 L)
    (heven : ∀ b ∈ L, Even b) : IsAdmissibleMultiIndex 2 (L.map (· / 2)) := by
  rw [isAdmissibleMultiIndex_iff] at hL ⊢
  refine ⟨fun x hx ↦ ?_, ?_, fun _ _ ↦ isAdmissibleMod_two _⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    have hpos := hL.1 b hb; obtain ⟨k, hk⟩ := heven b hb; omega
  · clear heven; induction L with | nil => simp | cons a L' ih =>
      rcases L' with _ | ⟨b, L''⟩ <;> [simp; skip]
      have hch := List.isChain_cons_cons.mp hL.2.1; rw [isAdmissibleStep_iff] at hch
      exact List.isChain_cons_cons.mpr ⟨by rw [isAdmissibleStep_iff]; dsimp only; omega,
        ih ⟨fun x hx ↦ hL.1 x (List.mem_cons_of_mem a hx), hch.2, fun _ _ ↦ isAdmissibleMod_two _⟩⟩

private lemma isAdmissible_half_append_dyadic2 {L' : List ℕ} {m : ℕ}
    (hL : IsAdmissibleMultiIndex 2 (L' ++ (2 ^ (m + 1) + 1) :: dyadicSuffix2 m))
    (heven : ∀ b ∈ L', Even b) :
    IsAdmissibleMultiIndex 2 (L'.map (· / 2) ++ dyadicSuffix2 m) := by
  have hLm := (isAdmissibleMultiIndex_iff 2 _).mp hL
  have hLc := hLm.2.1; rw [List.isChain_append] at hLc
  have hhalf := (isAdmissibleMultiIndex_iff 2 _).mp (isAdmissible_half_of_even'
    ((isAdmissibleMultiIndex_iff 2 L').mpr ⟨fun x hx ↦ hLm.1 x (List.mem_append_left _ hx),
      hLc.1, fun _ _ ↦ isAdmissibleMod_two _⟩) heven)
  have hds := (isAdmissibleMultiIndex_iff 2 _).mp (dyadicSuffix2_admissible m)
  refine (isAdmissibleMultiIndex_iff 2 _).mpr ⟨fun x hx ↦ ?_,
    List.isChain_append.mpr ⟨hhalf.2.1, hds.2.1, fun x hx y hy ↦ ?_⟩,
    fun _ _ ↦ isAdmissibleMod_two _⟩
  · rcases List.mem_append.mp hx with h | h <;> [exact hhalf.1 x h; exact hds.1 x h]
  · rw [List.getLast?_map] at hx; obtain ⟨x₀, hx₀, rfl⟩ := Option.mem_map.mp hx
    have hstep : 2 * (2 ^ (m + 1) + 1) ≤ x₀ := hLc.2.2 x₀ hx₀ (2 ^ (m + 1) + 1) rfl
    cases m with | zero => simp [dyadicSuffix2] at hy | succ k =>
      have hyk : y = 2 ^ (k + 1) := by simpa [dyadicSuffix2] using hy.symm
      subst hyk; rw [isAdmissibleStep_iff, pow_succ']; omega

/-- Ideal presentation $I_{BSpin^c} = \langle w_1, v_0, v_1, v_2, \dots \rangle$. -/
theorem bspincRelIdeal_eq_span_bspincGen :
    bspincRelIdeal = Ideal.span (Set.insert (symmW 1) (Set.range bspincGen)) := by
  apply le_antisymm
  · let J : Ideal (TauCeti.SymmetricFunction (ZMod 2)) :=
      Ideal.span (Set.insert (symmW 1) (Set.range bspincGen))
    have hbsoJ : bsoRelIdeal ≤ J := bsoRelIdeal_def ▸ Ideal.span_le.mpr
      (Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_insert _ _)))
    have hword : ∀ n : ℕ, ∀ I : AdmissibleSqIndex, I.1.length ≤ n →
        symmSteenrodWord' I.1 (symmW 3) ∈ J := by
      intro n; induction n using Nat.strong_induction_on with | ind n ih =>
        intro I hIn; have hspec := splitRevDyadic2_spec 0 I.1.reverse
        cases hs : splitRevDyadic2 0 I.1.reverse with
        | none =>
          rw [hs] at hspec; rw [show I.1 = dyadicSuffix2 I.1.length by
            simpa [dyadicSuffix2] using hspec, ← bspincGen_eq_symmSteenrodWord]
          exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨I.1.length, rfl⟩)
        | some v =>
          rcases v with ⟨R', a, m⟩; rw [hs] at hspec
          have hsplit : I.1 = R'.reverse ++ a :: dyadicSuffix2 m := by
            simpa [dyadicSuffix2] using hspec.1
          have hne := hspec.2; have hadm := (isAdmissibleMultiIndex_iff 2 I.1).mp I.2
          have hcase : (m = 0 ∧ a = 1) ∨ 2 ^ (m + 1) + 1 ≤ a := by cases m with
            | zero => have hpos := hadm.1 a (by rw [hsplit]; simp); rw [pow_one] at hne ⊢
                      by_cases ha1 : a = 1 <;> [exact Or.inl ⟨rfl, ha1⟩; exact Or.inr (by omega)]
            | succ k =>
              right; have hc := hadm.2.1; rw [hsplit, dyadicSuffix2, List.isChain_append] at hc
              have hstep : 2 * 2 ^ (k + 1) ≤ a := (List.isChain_cons_cons.mp hc.2.1).1
              rw [pow_succ'] at hstep; omega
          rw [hsplit, symmSteenrodWord'_append, symmSteenrodWord', ← bspincGen_eq_symmSteenrodWord]
          rcases hcase with ⟨rfl, rfl⟩ | ha_ge
          · rw [bspincGen_zero, symmSteenrodSq_one_symmW (by decide : 1 ≤ 3),
              show ((3 - 1 : ℕ) : ZMod 2) = 0 by decide, zero_smul, add_zero]
            have hbso_mem A z (hz : z ∈ bsoRelIdeal) : symmSteenrodWord' A z ∈ bsoRelIdeal := by
              induction A with | nil => exact hz | cons b _ ihA =>
                exact symmSteenrodSq_mem_bsoRelIdeal b ihA
            exact hbsoJ (hbso_mem R'.reverse _ (Ideal.mul_mem_right _ _
              (bsoRelIdeal_def ▸ Ideal.subset_span (Set.mem_singleton _))))
          · rcases eq_or_lt_of_le ha_ge with rfl | hgt
            · rw [symmSteenrodSq_eq_mul_self_of_isThomHomogeneous (isThomHomogeneous_bspincGen m),
                symmSteenrodWord'_mul_self]
              split_ifs with heven
              · have hsub := isAdmissible_half_append_dyadic2 (hsplit ▸ I.2) heven
                have hdslen k : (dyadicSuffix2 k).length = k := by
                  induction k <;> simp [dyadicSuffix2, *]
                have hlt : (R'.reverse.map (· / 2) ++ dyadicSuffix2 m).length < n := by
                  rw [hsplit] at hIn; simp [hdslen] at hIn ⊢; omega
                have hmem := ih _ hlt ⟨_, hsub⟩ le_rfl
                rw [symmSteenrodWord'_append, ← bspincGen_eq_symmSteenrodWord] at hmem
                exact Ideal.mul_mem_left J _ hmem
              · exact Ideal.zero_mem J
            · rw [symmSteenrodSq_eq_zero_of_thomWeight_lt (isThomHomogeneous_bspincGen m) hgt,
                show ∀ A, symmSteenrodWord' A 0 = 0 from fun A ↦ by
                  induction A <;> simp [symmSteenrodWord', *]]; exact Ideal.zero_mem J
    rw [bspincRelIdeal_def, Ideal.span_le]; rintro x (rfl | ⟨θ, rfl⟩)
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · have hθ : θ ∈ (⊤ : Submodule (ZMod 2) ModTwoSteenrodAlgebra) := trivial
      rw [← span_admissibleSqIndex_steenrodWord_eq_top] at hθ
      induction hθ using Submodule.span_induction with
      | mem _ hI =>
        obtain ⟨I, rfl⟩ := hI; dsimp only
        rw [show symmModTwoSteenrodHom (steenrodWord I.1) (symmW 3) =
            symmSteenrodWord' I.1 (symmW 3) by
          induction I.1 with | nil => simp [symmSteenrodWord'] | cons a L ihL =>
            rw [steenrodWord_cons, map_mul, mul_apply_eq_comp,
              symmModTwoSteenrodHom_steenrodSqGen, ihL]; rfl]
        exact hword I.1.length I le_rfl
      | zero => simp
      | add _ _ _ _ hx hy => simp only [map_add, LinearMap.add_apply]; exact Ideal.add_mem J hx hy
      | smul _ _ _ hx =>
        simp only [map_smul, LinearMap.smul_apply]; rw [Algebra.smul_def]
        exact Ideal.mul_mem_left J _ hx
  · exact Ideal.span_le.mpr fun x hx ↦ hx.elim (· ▸ symmW_one_mem_bspincRelIdeal)
      fun ⟨n, hn⟩ ↦ hn ▸ bspincGen_mem_bspincRelIdeal n

/-! ### Part 4: Polynomial Ring $H^*(BSpin^c)$ and Nontriviality of $w_2$ -/

/-- Index subtype
`{i : ℕ // (i = 2 ∨ 4 ≤ i) ∧ ¬ isPowTwoAddOne i}` for polynomial generators of $H^*(BSpin^c)$. -/
abbrev BSpincIndex : Type := {i : ℕ // (i = 2 ∨ 4 ≤ i) ∧ ¬ isPowTwoAddOne i}

private lemma algHom_aeval_mv' {σ A B : Type*} [CommRing A] [CommRing B] [Algebra (ZMod 2) A]
    [Algebra (ZMod 2) B] (g : A →ₐ[ZMod 2] B) (f : σ → A) (p : MvPolynomial σ (ZMod 2)) :
    g (MvPolynomial.aeval f p) = MvPolynomial.aeval (fun s ↦ g (f s)) p := by
  rw [← AlgHom.comp_apply]; congr 1; exact MvPolynomial.algHom_ext fun r ↦ by simp

private lemma aeval_congr_vars' {R : Type*} [CommSemiring R] [Algebra (ZMod 2) R]
    (p : MvPolynomial ℕ (ZMod 2)) {f g : ℕ → R}
    (h : ∀ μ ∈ p.support, ∀ s, μ s ≠ 0 → f s = g s) :
    MvPolynomial.aeval f p = MvPolynomial.aeval g p := by
  conv_lhs => rw [MvPolynomial.as_sum (p := p)]
  conv_rhs => rw [MvPolynomial.as_sum (p := p)]
  rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]; congr 1
  exact Finset.prod_congr rfl fun s hs ↦ by
    dsimp only; rw [h μ hμ s (Finsupp.mem_support_iff.mp hs)]

private lemma aeval_rel_support {σ : Type*} (Φ : (ℕ →₀ ℕ) → (σ →₀ ℕ) → Prop) (h0 : Φ 0 0)
    (hadd : ∀ {ν₁ ν₂ ρ₁ ρ₂}, Φ ν₁ ρ₁ → Φ ν₂ ρ₂ → Φ (ν₁ + ν₂) (ρ₁ + ρ₂))
    {f : ℕ → MvPolynomial σ (ZMod 2)} (p : MvPolynomial ℕ (ZMod 2))
    (hf : ∀ ν ∈ p.support, ∀ r, ν r ≠ 0 → ∀ ρ ∈ (f r).support, Φ (Finsupp.single r 1) ρ) :
    ∀ ρ ∈ (MvPolynomial.aeval f p).support, ∃ ν ∈ p.support, Φ ν ρ := by
  classical
  have hmul : ∀ {A B : MvPolynomial σ (ZMod 2)} {ν₁ ν₂ : ℕ →₀ ℕ}, (∀ ρ ∈ A.support, Φ ν₁ ρ) →
      (∀ ρ ∈ B.support, Φ ν₂ ρ) → ∀ ρ ∈ (A * B).support, Φ (ν₁ + ν₂) ρ := fun hA hB ρ hρ ↦ by
    obtain ⟨ρ₁, hρ₁, ρ₂, hρ₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hρ)
    exact hadd (hA ρ₁ hρ₁) (hB ρ₂ hρ₂)
  have hmon : ∀ ν : ℕ →₀ ℕ, (∀ r, ν r ≠ 0 → ∀ ρ ∈ (f r).support, Φ (Finsupp.single r 1) ρ) →
      ∀ ρ ∈ (MvPolynomial.aeval f (MvPolynomial.monomial ν (1 : ZMod 2))).support, Φ ν ρ := by
    intro ν hν; induction ν using Finsupp.induction with
    | zero => simp only [MvPolynomial.monomial_zero', map_one, MvPolynomial.support_one,
        Finset.mem_singleton]; rintro _ rfl; exact h0
    | single_add r k ν' hrm _ ih =>
      have hsplit : MvPolynomial.monomial (Finsupp.single r k + ν') (1 : ZMod 2) =
          MvPolynomial.X r ^ k * MvPolynomial.monomial ν' (1 : ZMod 2) := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      have hfr := hν r (by simp [Finsupp.notMem_support_iff.mp hrm, ‹k ≠ 0›])
      have hpow : ∀ m : ℕ, ∀ ρ ∈ (f r ^ m).support, Φ (Finsupp.single r m) ρ := fun m ↦ by
        induction m with
        | zero => simp only [pow_zero, Finsupp.single_zero, MvPolynomial.support_one,
            Finset.mem_singleton]; rintro _ rfl; exact h0
        | succ m ihm => rw [pow_succ, Finsupp.single_add]; exact hmul ihm hfr
      rw [hsplit, map_mul, map_pow, MvPolynomial.aeval_X]
      exact hmul (hpow k) (ih fun s hs ↦
        hν s (by simp [show s ≠ r from fun h ↦ hrm (h ▸ Finsupp.mem_support_iff.mpr hs), hs]))
  have hp_eq := mv_as_sum_monomial_one' p; conv in MvPolynomial.aeval f p => rw [hp_eq]
  rw [map_sum]; intro ρ hρ
  obtain ⟨ν, hν, hρν⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hρ)
  exact ⟨ν, hν, hmon ν (hf ν hν) ρ hρν⟩

private lemma aeval_vars_pred' {σ : Type*} {P : σ → Prop} {Q : ℕ → Prop}
    {f : ℕ → MvPolynomial σ (ZMod 2)} (hf : ∀ r, Q r → ∀ μ ∈ (f r).support, ∀ i, μ i ≠ 0 → P i)
    (p : MvPolynomial ℕ (ZMod 2)) (hp : ∀ ν ∈ p.support, ∀ r, ν r ≠ 0 → Q r) :
    ∀ μ ∈ (MvPolynomial.aeval f p).support, ∀ i, μ i ≠ 0 → P i := fun μ hμ i hi ↦
  (aeval_rel_support (fun _ ρ ↦ ∀ j, ρ j ≠ 0 → P j) (fun _ hj ↦ absurd rfl hj) (fun h₁ h₂ j hj ↦ by
    rw [Finsupp.coe_add, Pi.add_apply] at hj
    exact if hj₁ : _ = 0 then h₂ j (by rwa [hj₁, zero_add] at hj) else h₁ j hj₁)
    p (fun ν hν r hr ↦ hf r (hp ν hν r hr)) μ hμ).choose_spec.2 i hi

private lemma not_bspincIndex_iff (r : ℕ) : (r = 0 ∨ (2 ≤ r ∧ r = 2 ^ Nat.log 2 r)) ↔
    ¬ ((r + 1 = 2 ∨ 4 ≤ r + 1) ∧ ¬ isPowTwoAddOne (r + 1)) := by
  constructor
  · rintro (rfl | ⟨hr2, hpow⟩) ⟨_, hnot⟩; · omega
    rcases Nat.eq_zero_or_pos (Nat.log 2 r) with hl | hl
    · rw [hl, pow_zero] at hpow; omega
    · exact hnot (isPowTwoAddOne_iff.mpr ⟨Nat.log 2 r, hl, by omega⟩)
  · intro h; by_cases hr0 : r = 0; · exact Or.inl hr0
    by_cases hr1 : r = 1; · exfalso; apply h; subst hr1; exact ⟨Or.inl rfl, by decide⟩
    right; refine ⟨by omega, ?_⟩; by_cases h4 : 4 ≤ r + 1
    · obtain ⟨n, _, hn⟩ := isPowTwoAddOne_iff.mp (by_contra fun hnot ↦ h ⟨Or.inr h4, hnot⟩)
      rw [show r = 2 ^ n by omega, Nat.log_pow (by omega)]
    · obtain rfl : r = 2 := by omega
      decide

private lemma eq_two_pow_succ_of_le_two {r : ℕ} (h : 2 ≤ r ∧ r = 2 ^ Nat.log 2 r) :
    r = 2 ^ ((Nat.log 2 r - 1) + 1) := by
  have hlog : 1 ≤ Nat.log 2 r := by
    by_contra h0; have := h.2; rw [show Nat.log 2 r = 0 by omega, pow_zero] at this; omega
  rw [Nat.sub_add_cancel hlog]; exact h.2

/-- Recursive map $X_r \mapsto w_{r+1}$ sending $w_1 \mapsto 0$ and reducing $w_{2^{n+1}+1}$. -/
def bspincCoeffMap (r : ℕ) : MvPolynomial BSpincIndex (ZMod 2) :=
  if h0 : r = 0 then 0 else if h : 2 ≤ r ∧ r = 2 ^ Nat.log 2 r then
    MvPolynomial.aeval (fun s ↦ if _ : s < r then bspincCoeffMap s else 0)
      (bspincDecompPoly (Nat.log 2 r - 1))
  else MvPolynomial.X ⟨r + 1, by_contra fun hn ↦ ((not_bspincIndex_iff r).mpr hn).elim h0 h⟩
termination_by r
decreasing_by exact ‹s < r›

/-- `bspincCoeffMap 0 = 0` (image of $w_1$). -/
@[simp] theorem bspincCoeffMap_zero : bspincCoeffMap 0 = 0 := by rw [bspincCoeffMap]; simp
/-- `bspincCoeffMap (2 ^ (n + 1))` reduces via `bspincDecompPoly n` (image of $w_{2^{n+1}+1}$). -/
theorem bspincCoeffMap_two_pow_succ (n : ℕ) :
    bspincCoeffMap (2 ^ (n + 1)) = MvPolynomial.aeval bspincCoeffMap (bspincDecompPoly n) := by
  have h2 : 2 ≤ 2 ^ (n + 1) := Nat.le_self_pow (Nat.succ_ne_zero n) 2
  rw [bspincCoeffMap]; split_ifs with h0 h
  · exact absurd h0 (Nat.two_pow_pos _).ne'
  · rw [Nat.log_pow (by omega), Nat.add_sub_cancel]
    exact aeval_congr_vars' (bspincDecompPoly n) fun μ hμ s hs ↦ by
      split_ifs with hlt <;> [rfl; exact absurd (vars_lt_bspincDecompPoly n μ hμ s hs) hlt]
  · exact absurd ⟨h2, by rw [Nat.log_pow (by omega)]⟩ h
/-- `bspincCoeffMap 2 = 0` (image of $w_3$). -/
@[simp] theorem bspincCoeffMap_two : bspincCoeffMap 2 = 0 := by
  simpa [bspincDecompPoly_def, symmToMv_symmW_succ] using bspincCoeffMap_two_pow_succ 0

private lemma bspincCoeffMap_eq_X {r : ℕ} (hr0 : r ≠ 0)
    (hpow : ¬ (2 ≤ r ∧ r = 2 ^ Nat.log 2 r)) : bspincCoeffMap r = MvPolynomial.X ⟨r + 1,
      by_contra fun hn ↦ ((not_bspincIndex_iff r).mpr hn).elim hr0 hpow⟩ := by
  rw [bspincCoeffMap]; split_ifs <;> [exact absurd ‹r = 0› hr0; rfl]

/-- `bspincCoeffMap 1 = MvPolynomial.X ⟨2, Or.inl rfl, by decide⟩` (image of $w_2$). -/
@[simp] theorem bspincCoeffMap_one :
    bspincCoeffMap 1 = MvPolynomial.X ⟨2, Or.inl rfl, by decide⟩ :=
  bspincCoeffMap_eq_X (by decide) (by omega)
/-- For `i : BSpincIndex`, `bspincCoeffMap (i.1 - 1) = MvPolynomial.X i`. -/
@[simp] theorem bspincCoeffMap_sub_one (i : BSpincIndex) :
    bspincCoeffMap (i.1 - 1) = MvPolynomial.X i := by
  have hi1 : 1 ≤ i.1 := by rcases i.2.1 with h | h <;> omega
  have hnot := not_or.mp (mt (not_bspincIndex_iff (i.1 - 1)).mp
    (by rw [Nat.sub_add_cancel hi1]; exact not_not.mpr i.2))
  rw [bspincCoeffMap_eq_X hnot.1 hnot.2]; congr 1; exact Subtype.ext (Nat.sub_add_cancel hi1)

private def symmToBSpincMv :
    TauCeti.SymmetricFunction (ZMod 2) →ₐ[ZMod 2] MvPolynomial BSpincIndex (ZMod 2) :=
  (MvPolynomial.aeval bspincCoeffMap).comp symmToMv.toAlgHom

private lemma symmToBSpincMv_mem_eq_zero {x : TauCeti.SymmetricFunction (ZMod 2)}
    (hx : x ∈ bspincRelIdeal) : symmToBSpincMv x = 0 := by
  rw [bspincRelIdeal_eq_span_bspincGen] at hx
  refine (Ideal.span_le.mpr ?_ : Ideal.span (Set.insert (symmW 1) (Set.range bspincGen)) ≤
      RingHom.ker symmToBSpincMv.toRingHom) hx
  rintro y (rfl | ⟨n, rfl⟩)
  · simp [symmToBSpincMv]
  · change symmToBSpincMv (bspincGen n) = 0; rw [symmToBSpincMv, AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom, symmToMv_bspincGen, map_add, MvPolynomial.aeval_X,
      bspincCoeffMap_two_pow_succ, zmod2_add_self]

/-- Forward algebra homomorphism `(SymmetricFunction (ZMod 2) ⧸ bspincRelIdeal) →ₐ[ZMod 2]
MvPolynomial BSpincIndex (ZMod 2)`. -/
def bspincToMvHom : (TauCeti.SymmetricFunction (ZMod 2) ⧸ bspincRelIdeal) →ₐ[ZMod 2]
    MvPolynomial BSpincIndex (ZMod 2) :=
  Ideal.Quotient.liftₐ bspincRelIdeal symmToBSpincMv fun _ hx ↦ symmToBSpincMv_mem_eq_zero hx

private lemma bspincToMvHom_mk (x : TauCeti.SymmetricFunction (ZMod 2)) :
    bspincToMvHom (Ideal.Quotient.mk bspincRelIdeal x) = symmToBSpincMv x := rfl

/-- Inverse algebra homomorphism `MvPolynomial BSpincIndex (ZMod 2) →ₐ[ZMod 2]
(SymmetricFunction (ZMod 2) ⧸ bspincRelIdeal)`. -/
def mvToBSpincHom : MvPolynomial BSpincIndex (ZMod 2) →ₐ[ZMod 2]
    (TauCeti.SymmetricFunction (ZMod 2) ⧸ bspincRelIdeal) :=
  MvPolynomial.aeval fun i : BSpincIndex ↦ Ideal.Quotient.mk bspincRelIdeal (symmW i.1)

private lemma mvToBSpincHom_bspincCoeffMap (r : ℕ) :
    mvToBSpincHom (bspincCoeffMap r) = Ideal.Quotient.mk bspincRelIdeal (symmW (r + 1)) := by
  induction r using Nat.strong_induction_on with | ind r ih =>
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [bspincCoeffMap_zero, map_zero, zero_add, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
      exact symmW_one_mem_bspincRelIdeal
    · by_cases hpow : 2 ≤ r ∧ r = 2 ^ Nat.log 2 r
      · set n := Nat.log 2 r - 1; have hrn := eq_two_pow_succ_of_le_two hpow
        have hmk (p : MvPolynomial ℕ (ZMod 2)) : Ideal.Quotient.mk bspincRelIdeal
            (symmToMv.symm p) = MvPolynomial.aeval (fun s ↦
              Ideal.Quotient.mk bspincRelIdeal (symmW (s + 1))) p := by
          change ((Ideal.Quotient.mkₐ (ZMod 2) bspincRelIdeal).comp symmToMv.symm.toAlgHom) p = _
          congr 1; exact MvPolynomial.algHom_ext fun s ↦ by simp
        rw [hrn, bspincCoeffMap_two_pow_succ, algHom_aeval_mv',
          aeval_congr_vars' (bspincDecompPoly n) (fun μ hμ s hs ↦
            ih s (hrn ▸ vars_lt_bspincDecompPoly n μ hμ s hs)),
          ← hmk, bspincDecompPoly_def, map_sub, AlgEquiv.symm_apply_apply, symmToMv_symm_X,
          map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr (bspincGen_mem_bspincRelIdeal n), zero_sub,
          ← hrn]; exact zmod2_eq_of_add_eq_zero (neg_add_cancel _)
      · rw [bspincCoeffMap_eq_X hr0 hpow, mvToBSpincHom, MvPolynomial.aeval_X]

/-- Canonical $\mathbb{F}_2$-algebra isomorphism
$H^*(BSpin^c) \cong \mathbb{F}_2[w_i : i = 2 \text{ or } i \ge 4,\, i \ne 2^n + 1]$. -/
def bspincAlgEquiv : (TauCeti.SymmetricFunction (ZMod 2) ⧸ bspincRelIdeal) ≃ₐ[ZMod 2]
    MvPolynomial {i : ℕ // (i = 2 ∨ 4 ≤ i) ∧ ¬ isPowTwoAddOne i} (ZMod 2) :=
  AlgEquiv.ofAlgHom bspincToMvHom mvToBSpincHom
    (MvPolynomial.algHom_ext fun i ↦ by
      rw [AlgHom.comp_apply, AlgHom.id_apply, mvToBSpincHom, MvPolynomial.aeval_X,
        bspincToMvHom_mk, symmToBSpincMv, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        symmToMv_symmW_of_pos (by rcases i.2.1 with h | h <;> omega), MvPolynomial.aeval_X,
        bspincCoeffMap_sub_one])
    (AlgHom.ext fun q ↦ by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [AlgHom.comp_apply, AlgHom.id_apply, bspincToMvHom_mk, symmToBSpincMv, AlgHom.comp_apply]
      conv_rhs => rw [← AlgEquiv.symm_apply_apply symmToMv f]
      change (mvToBSpincHom.comp (MvPolynomial.aeval bspincCoeffMap)) (symmToMv f) =
        ((Ideal.Quotient.mkₐ (ZMod 2) bspincRelIdeal).comp symmToMv.symm.toAlgHom) (symmToMv f)
      congr 1; exact MvPolynomial.algHom_ext fun r ↦ by simp [mvToBSpincHom_bspincCoeffMap])

/-- Evaluation of `bspincAlgEquiv` on `mk (symmW j)` when `0 < j`. -/
theorem bspincAlgEquiv_mk_symmW_of_pos {j : ℕ} (hj : 0 < j) :
    bspincAlgEquiv (Ideal.Quotient.mk bspincRelIdeal (symmW j)) = bspincCoeffMap (j - 1) := by
  change bspincToMvHom (Ideal.Quotient.mk bspincRelIdeal (symmW j)) = _
  rw [bspincToMvHom_mk, symmToBSpincMv, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    symmToMv_symmW_of_pos hj, MvPolynomial.aeval_X]
/-- `bspincAlgEquiv` sends `mk (symmW 1)` to `0`. -/
theorem bspincAlgEquiv_mk_symmW_one : bspincAlgEquiv
    (Ideal.Quotient.mk bspincRelIdeal (symmW 1)) = 0 := by simp [bspincAlgEquiv_mk_symmW_of_pos]
/-- `bspincAlgEquiv` sends `mk (symmW 2)` to `MvPolynomial.X ⟨2, Or.inl rfl, by decide⟩`. -/
@[simp] theorem bspincAlgEquiv_mk_symmW_two : bspincAlgEquiv (Ideal.Quotient.mk bspincRelIdeal
    (symmW 2)) = MvPolynomial.X ⟨2, Or.inl rfl, by decide⟩ := by
  simp [bspincAlgEquiv_mk_symmW_of_pos (Nat.zero_lt_succ 1)]
/-- `bspincAlgEquiv` sends `mk (symmW 3)` to `0`. -/
theorem bspincAlgEquiv_mk_symmW_three : bspincAlgEquiv (Ideal.Quotient.mk bspincRelIdeal
    (symmW 3)) = 0 := by simp [bspincAlgEquiv_mk_symmW_of_pos (Nat.zero_lt_succ 2)]
/-- `bspincAlgEquiv` reduces `mk (symmW (2 ^ (n + 1) + 1))` via `bspincDecompPoly n`. -/
@[simp] theorem bspincAlgEquiv_mk_symmW_two_pow_add_one (n : ℕ) : bspincAlgEquiv
    (Ideal.Quotient.mk bspincRelIdeal (symmW (2 ^ (n + 1) + 1))) =
      MvPolynomial.aeval bspincCoeffMap (bspincDecompPoly n) := by
  rw [bspincAlgEquiv_mk_symmW_of_pos (Nat.add_pos_right _ Nat.one_pos), Nat.add_sub_cancel,
    bspincCoeffMap_two_pow_succ]
/-- `bspincAlgEquiv` maps `symmW i` (`(i = 2 ∨ 4 ≤ i) ∧ ¬ isPowTwoAddOne i`) to `X ⟨i, hi⟩`. -/
@[simp] theorem bspincAlgEquiv_mk_symmW_of_bspincIndex {i : ℕ}
    (hi : (i = 2 ∨ 4 ≤ i) ∧ ¬ isPowTwoAddOne i) :
    bspincAlgEquiv (Ideal.Quotient.mk bspincRelIdeal (symmW i)) = MvPolynomial.X ⟨i, hi⟩ := by
  rw [bspincAlgEquiv_mk_symmW_of_pos (by rcases hi.1 with rfl | h4 <;> omega)]
  exact bspincCoeffMap_sub_one ⟨i, hi⟩
/-- Inverse evaluation `bspincAlgEquiv.symm (MvPolynomial.X i) = mk (symmW i.1)`. -/
@[simp] theorem bspincAlgEquiv_symm_X (i : BSpincIndex) :
    bspincAlgEquiv.symm (MvPolynomial.X i) = Ideal.Quotient.mk bspincRelIdeal (symmW i.1) := by
  rw [AlgEquiv.symm_apply_eq, bspincAlgEquiv_mk_symmW_of_bspincIndex i.2]
/-- In $H^*(BSpin^c)$, $w_1 = 0$. -/
@[simp] theorem bspinc_w1_eq_zero : Ideal.Quotient.mk bspincRelIdeal (symmW 1) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr symmW_one_mem_bspincRelIdeal
/-- In $H^*(BSpin^c)$, $w_3 = 0$. -/
@[simp] theorem bspinc_w3_eq_zero : Ideal.Quotient.mk bspincRelIdeal (symmW 3) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr symmW_three_mem_bspincRelIdeal
/-- In $H^*(BSpin^c)$, $w_2 \ne 0$ ($w_2$ survives as a free polynomial generator). -/
theorem bspinc_w2_ne_zero : Ideal.Quotient.mk bspincRelIdeal (symmW 2) ≠ 0 := fun h ↦
  MvPolynomial.X_ne_zero (R := ZMod 2) (⟨2, Or.inl rfl, by decide⟩ : BSpincIndex)
    (by simpa using congrArg bspincAlgEquiv h)

/-! ### Part 5: Thom-Order Compatibility, `bspincNormLift`, and `bspincNormMap` -/

/-- Variable shift `MvPolynomial BSpincIndex (ZMod 2) →ₐ[ZMod 2] MvPolynomial ℕ (ZMod 2)`. -/
def bspincNormLift : MvPolynomial BSpincIndex (ZMod 2) →ₐ[ZMod 2] MvPolynomial ℕ (ZMod 2) :=
  MvPolynomial.rename fun i : BSpincIndex ↦ i.1 - 1
/-- Definitional unfolding of `bspincNormLift`. -/
lemma bspincNormLift_def : bspincNormLift =
    MvPolynomial.rename (R := ZMod 2) (fun i : BSpincIndex ↦ i.1 - 1) := by rw [bspincNormLift]
/-- `bspincNormLift` sends `MvPolynomial.X i` to `MvPolynomial.X (i.1 - 1)`. -/
@[simp, grind =] theorem bspincNormLift_X (i : BSpincIndex) :
    bspincNormLift (MvPolynomial.X i) = MvPolynomial.X (i.1 - 1) := by
  rw [bspincNormLift_def, MvPolynomial.rename_X]

private lemma bspincNormLift_bspincAlgEquiv_mk (f : TauCeti.SymmetricFunction (ZMod 2)) :
    bspincNormLift (bspincAlgEquiv (Ideal.Quotient.mk bspincRelIdeal f)) =
      MvPolynomial.aeval (fun r ↦ bspincNormLift (bspincCoeffMap r)) (symmToMv f) := by
  change bspincNormLift (bspincToMvHom _) = _; rw [bspincToMvHom_mk, symmToBSpincMv,
    AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, algHom_aeval_mv']

private lemma bspincNormLift_bspincCoeffMap_props (r : ℕ) :
    (∀ ρ ∈ (bspincNormLift (bspincCoeffMap r)).support, thomWeight ρ = r + 1) ∧
    (∀ ρ ∈ (bspincNormLift (bspincCoeffMap r)).support, ∀ v, ρ v ≠ 0 → v ≤ r) := by
  induction r using Nat.strong_induction_on with | ind r ih =>
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    · by_cases hpow : 2 ≤ r ∧ r = 2 ^ Nat.log 2 r
      · set n := Nat.log 2 r - 1; have hrn := eq_two_pow_succ_of_le_two hpow
        have hcomp : bspincNormLift (bspincCoeffMap r) = MvPolynomial.aeval
            (fun s ↦ bspincNormLift (bspincCoeffMap s)) (bspincDecompPoly n) := by
          rw [hrn, bspincCoeffMap_two_pow_succ, algHom_aeval_mv']
        refine ⟨fun ρ hρ ↦ ?_, fun ρ hρ v hv ↦ ?_⟩ <;> rw [hcomp] at hρ
        · obtain ⟨ν, hν, heq⟩ := aeval_rel_support (fun ν α ↦ thomWeight α = thomWeight ν)
            rfl (fun h₁ h₂ ↦ by rw [thomWeight_add, thomWeight_add, h₁, h₂])
            (bspincDecompPoly n) (fun ν hν s hs α hα ↦ by
              rw [thomWeight_single, one_mul, (ih s (hrn ▸ vars_lt_bspincDecompPoly n ν hν s hs)).1
                α hα]) ρ hρ
          rw [heq, thomWeight_of_mem_bspincDecompPoly n hν, ← hrn]
        · exact aeval_vars_pred' (P := fun w ↦ w ≤ r) (Q := fun s ↦ s < r)
            (fun s hs μ hμ w hw ↦ le_trans ((ih s hs).2 μ hμ w hw) (by omega))
            (bspincDecompPoly n) (fun ν hν s hs ↦ hrn ▸ vars_lt_bspincDecompPoly n ν hν s hs)
            ρ hρ v hv
      · rw [bspincCoeffMap_eq_X hr0 hpow, bspincNormLift_X, Nat.add_sub_cancel]
        refine ⟨fun ρ hρ ↦ ?_, fun ρ hρ v hv ↦ ?_⟩ <;>
          rw [MvPolynomial.support_X, Finset.mem_singleton] at hρ <;> subst hρ
        · rw [thomWeight_single, one_mul]
        · rw [Finsupp.single_apply] at hv
          split_ifs at hv <;> [omega; exact absurd rfl hv]

private lemma thomMonoLT_bspincNormLift_bspincCoeffMap (r : ℕ) :
    ∀ ρ ∈ (bspincNormLift (bspincCoeffMap r)).support,
      ρ = Finsupp.single r 1 ∨ thomMonoLT ρ (Finsupp.single r 1) := by
  intro ρ hρ; rcases eq_or_ne r 0 with rfl | hr0
  · simp at hρ
  · by_cases hpow : 2 ≤ r ∧ r = 2 ^ Nat.log 2 r
    · right; set n := Nat.log 2 r - 1; have hrn := eq_two_pow_succ_of_le_two hpow
      have hcomp : bspincNormLift (bspincCoeffMap r) = MvPolynomial.aeval
          (fun s ↦ bspincNormLift (bspincCoeffMap s)) (bspincDecompPoly n) := by
        rw [hrn, bspincCoeffMap_two_pow_succ, algHom_aeval_mv']
      refine thomMonoLT_of_weight_eq_of_vars_lt ?_ (fun v hv ↦ ?_) ⟨r, le_rfl, by simp⟩
      · rw [(bspincNormLift_bspincCoeffMap_props r).1 ρ hρ, thomWeight_single, one_mul]
      · rw [hcomp] at hρ
        exact aeval_vars_pred' (P := fun w ↦ w < r) (Q := fun s ↦ s < r) (fun s hs μ hμ w hw ↦
          lt_of_le_of_lt ((bspincNormLift_bspincCoeffMap_props s).2 μ hμ w hw) hs)
          (bspincDecompPoly n) (fun ν hν s hs ↦ hrn ▸ vars_lt_bspincDecompPoly n ν hν s hs)
          ρ hρ v hv
    · left; rw [bspincCoeffMap_eq_X hr0 hpow, bspincNormLift_X, MvPolynomial.support_X,
        Finset.mem_singleton] at hρ; rw [hρ, Nat.add_sub_cancel]

private lemma thomMonoLT_bspincNorm_aux (f : TauCeti.SymmetricFunction (ZMod 2)) :
    ∀ ρ ∈ (bspincNormLift (bspincAlgEquiv (Ideal.Quotient.mk bspincRelIdeal f))).support,
      ∃ ν ∈ (symmToMv f).support, ρ = ν ∨ thomMonoLT ρ ν := fun ρ hρ ↦ by
  rw [bspincNormLift_bspincAlgEquiv_mk] at hρ
  refine aeval_rel_support (fun ν α ↦ α = ν ∨ thomMonoLT α ν) (Or.inl rfl) (fun h₁ h₂ ↦ ?_)
    (symmToMv f) (fun _ _ r _ α hα ↦ thomMonoLT_bspincNormLift_bspincCoeffMap r α hα) ρ hρ
  rcases h₁ with rfl | hlt₁ <;> rcases h₂ with rfl | hlt₂ <;>
    [exact Or.inl rfl; exact Or.inr (thomMonoLT_add_left _ hlt₂);
      exact Or.inr (thomMonoLT_add_right hlt₁ _); exact Or.inr (thomMonoLT_add hlt₁ hlt₂)]

/-- Thom-order compatibility for `bspincNormLift (bspincAlgEquiv (mk f))`. -/
theorem thomMonoLT_bspincNorm (f : TauCeti.SymmetricFunction (ZMod 2)) {μ : ℕ →₀ ℕ}
    (hf : ∀ ν ∈ (symmToMv f).support, ν = μ ∨ thomMonoLT ν μ) :
    ∀ ρ ∈ (bspincNormLift (bspincAlgEquiv (Ideal.Quotient.mk bspincRelIdeal f))).support,
      ρ = μ ∨ thomMonoLT ρ μ := fun ρ hρ ↦ by
  obtain ⟨ν, hν, rfl | hlt₁⟩ := thomMonoLT_bspincNorm_aux f ρ hρ
  · exact hf ρ hν
  · exact Or.inr ((hf ν hν).elim (· ▸ hlt₁) (thomMonoLT_trans hlt₁))

/-- Strict Thom-order compatibility for `bspincNormLift (bspincAlgEquiv (mk f))`. -/
theorem thomMonoLT_bspincNorm_lt (f : TauCeti.SymmetricFunction (ZMod 2)) {μ : ℕ →₀ ℕ}
    (hf : ∀ ν ∈ (symmToMv f).support, thomMonoLT ν μ) :
    ∀ ρ ∈ (bspincNormLift (bspincAlgEquiv (Ideal.Quotient.mk bspincRelIdeal f))).support,
      thomMonoLT ρ μ := fun ρ hρ ↦ by
  obtain ⟨ν, hν, rfl | hlt₁⟩ := thomMonoLT_bspincNorm_aux f ρ hρ
  exacts [hf ρ hν, thomMonoLT_trans hlt₁ (hf ν hν)]

/-- Every entry of `buBasisPred I` satisfies `(i = 2 ∨ 4 ≤ i) ∧ ¬ isPowTwoAddOne i`. -/
theorem buBasisPred_mem_ge_two {I : AdmissibleSqIndex} (hI : buBasisPred I) :
    ∀ i ∈ I.1, (i = 2 ∨ 4 ≤ i) ∧ ¬ isPowTwoAddOne i := by
  rw [buBasisPred_iff] at hI; intro i hi; rcases hlst : I.1.getLast? with _ | l
  · exact absurd hi (by simp [List.getLast?_eq_none_iff.mp hlst])
  · have hge2 := le_trans (hI.2 l hlst) (le_of_mem_of_getLast?_admissible I.2 hi hlst)
    have hne3 : i ≠ 3 := fun h3 ↦ hI.1 i hi (h3 ▸ isPowTwoAddOne_iff.mpr ⟨1, le_rfl, by decide⟩)
    exact ⟨by omega, hI.1 i hi⟩

/-- On `buBasisPred I`, `bspincNormLift (bspincAlgEquiv (mk (symmWWord I.1)))` is `symmToMv`. -/
theorem bspincNormLift_bspincAlgEquiv_symmWWord_of_buBasisPred {I : AdmissibleSqIndex}
    (hI : buBasisPred I) :
    bspincNormLift (bspincAlgEquiv (Ideal.Quotient.mk bspincRelIdeal (symmWWord I.1))) =
      symmToMv (symmWWord I.1) := by
  have hwalk : ∀ L : List ℕ, (∀ i ∈ L, (i = 2 ∨ 4 ≤ i) ∧ ¬ isPowTwoAddOne i) →
      bspincNormLift (bspincAlgEquiv (Ideal.Quotient.mk bspincRelIdeal (symmWWord L))) =
        symmToMv (symmWWord L) := fun L hL ↦ by induction L with
    | nil => simp
    | cons a L' ih =>
      have ha := hL a List.mem_cons_self
      have ha0 : 0 < a := by rcases ha.1 with rfl | h4 <;> omega
      rw [symmWWord_cons, map_mul, map_mul, map_mul, bspincAlgEquiv_mk_symmW_of_bspincIndex ha,
        bspincNormLift_X, ih fun i hi ↦ hL i (List.mem_cons_of_mem a hi), map_mul,
        symmToMv_symmW_of_pos ha0]
  exact hwalk I.1 (buBasisPred_mem_ge_two hI)

private def symmetricThomToSymmLM :
    SymmetricThom →ₗ[ZMod 2] TauCeti.SymmetricFunction (ZMod 2) where
  toFun := SymmetricThom.toSymm; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- `ZMod 2`-linear map `bspincThom →ₗ[ZMod 2] MvPolynomial BSpincIndex (ZMod 2)`. -/
def bspincThomToMv : bspincThom →ₗ[ZMod 2] MvPolynomial BSpincIndex (ZMod 2) :=
  (bspincThomSubmodule.restrictScalars (ZMod 2)).liftQ (bspincAlgEquiv.toLinearMap.comp
      ((Ideal.Quotient.mkₐ (ZMod 2) bspincRelIdeal).toLinearMap.comp symmetricThomToSymmLM))
    fun u hu ↦ by
      have hu' : u.toSymm ∈ bspincRelIdeal := by simpa [bspincThomSubmodule_def] using hu
      change bspincAlgEquiv (Ideal.Quotient.mk bspincRelIdeal u.toSymm) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hu', map_zero]

/-- `bspincThomToMv (bspincThomMk u) = bspincAlgEquiv (mk u.toSymm)`. -/
@[simp, grind =] theorem bspincThomToMv_bspincThomMk (u : SymmetricThom) :
    bspincThomToMv (bspincThomMk u) = bspincAlgEquiv (Ideal.Quotient.mk bspincRelIdeal u.toSymm) :=
  by rw [bspincThomToMv, bspincThomMk_def]; rfl

/-- Composite map `bspincThom →ₗ[ZMod 2] MvPolynomial ℕ (ZMod 2)`. -/
def bspincNormMap : bspincThom →ₗ[ZMod 2] MvPolynomial ℕ (ZMod 2) :=
  bspincNormLift.toLinearMap.comp bspincThomToMv
/-- Definitional unfolding of `bspincNormMap`. -/
lemma bspincNormMap_def :
    bspincNormMap = bspincNormLift.toLinearMap.comp bspincThomToMv := by rw [bspincNormMap]
/-- Evaluation of `bspincNormMap` on a quotient element `bspincThomMk u`. -/
@[simp] theorem bspincNormMap_bspincThomMk (u : SymmetricThom) :
    bspincNormMap (bspincThomMk u) =
      bspincNormLift (bspincAlgEquiv (Ideal.Quotient.mk bspincRelIdeal u.toSymm)) := by
  rw [bspincNormMap_def, LinearMap.comp_apply, bspincThomToMv_bspincThomMk,
    AlgHom.toLinearMap_apply]

/-! ### Part 6: Linear Independence and Nonvanishing in $H^*(bu) = \mathcal{A}//E_1$ -/

/-- Davis–Wilson basis index subtype for $H^*(bu) = \mathcal{A}//E_1$. -/
abbrev buIndex : Type := { I : AdmissibleSqIndex // buBasisPred I }
/-- The empty basis index `[]` (representing `[1]`) in `buIndex`. -/
def buIndex_nil : buIndex := ⟨⟨[], isAdmissibleMultiIndex_nil 2⟩, buBasisPred_nil⟩
/-- The underlying list of `buIndex_nil` is `[]`. -/
@[simp, grind =] theorem buIndex_nil_val : buIndex_nil.1.1 = [] := by rw [buIndex_nil]

/-- Image of `[steenrodWord I]` under `buToBSpincThom` is `bspincThomMk (thomWord I thomClass)`. -/
theorem buToBSpincThom_mk_steenrodWord (I : List ℕ) :
    buToBSpincThom (steenrodHopfQuotMap steenrodSubalgE1 (steenrodWord I)) =
      bspincThomMk (thomWord I thomClass) := by
  rw [buToBSpincThom_mk, bspincThomClass_def, ← map_smul, smul_symmetricThom_eq, thomWord_def]

/-- Leading-term decomposition of `bspincNormMap (buToBSpincThom [Sq^I])` for `I : buIndex`. -/
theorem bspincNormMap_buToBSpincThom_eq (I : buIndex) :
    bspincNormMap (buToBSpincThom (steenrodHopfQuotMap steenrodSubalgE1 (steenrodWord I.1.1))) =
      MvPolynomial.monomial (wordMonom I.1.1) 1 +
        bspincNormLift
          (bspincAlgEquiv (Ideal.Quotient.mk bspincRelIdeal (thomRemainder I.1))) := by
  have hthom : (thomWord I.1.1 thomClass).toSymm = symmWWord I.1.1 + thomRemainder I.1 := by
    simpa using congrArg SymmetricThom.toSymm (lemma_thom I.1)
  rw [buToBSpincThom_mk_steenrodWord, bspincNormMap_bspincThomMk, hthom, map_add, map_add, map_add,
    bspincNormLift_bspincAlgEquiv_symmWWord_of_buBasisPred I.2, symmToMv_symmWWord]

/-- `wordMonom I.1.1` has coefficient `1` in `bspincNormMap (buToBSpincThom [Sq^I])`. -/
theorem coeff_wordMonom_bspincNormMap_buToBSpincThom (I : buIndex) : (bspincNormMap
    (buToBSpincThom (steenrodHopfQuotMap steenrodSubalgE1 (steenrodWord I.1.1)))).coeff
      (wordMonom I.1.1) = 1 := by
  have h0 : (bspincNormLift (bspincAlgEquiv (Ideal.Quotient.mk bspincRelIdeal
      (thomRemainder I.1)))).coeff (wordMonom I.1.1) = 0 :=
    MvPolynomial.notMem_support_iff.mp fun hm ↦ thomMonoLT_irrefl _
      (thomMonoLT_bspincNorm_lt (thomRemainder I.1) (thomMonoLT_thomRemainder I.1) _ hm)
  rw [bspincNormMap_buToBSpincThom_eq, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
    MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, h0, add_zero]

/-- Coefficients strictly above `wordMonom I.1.1` vanish in `bspincNormMap (buToBSpincThom)`. -/
theorem coeff_bspincNormMap_buToBSpincThom_eq_zero_of_thomMonoLT (I : buIndex) {μ : ℕ →₀ ℕ}
    (hμ : thomMonoLT (wordMonom I.1.1) μ) : (bspincNormMap
      (buToBSpincThom (steenrodHopfQuotMap steenrodSubalgE1 (steenrodWord I.1.1)))).coeff
        μ = 0 := by
  rw [bspincNormMap_buToBSpincThom_eq, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
    MvPolynomial.coeff_monomial,
    ite_eq_right_iff.mpr fun h ↦ absurd h fun heq ↦ thomMonoLT_irrefl _ (heq ▸ hμ),
    zero_add, ← MvPolynomial.notMem_support_iff]
  exact fun hm ↦ thomMonoLT_irrefl _ (thomMonoLT_trans hμ
    (thomMonoLT_bspincNorm_lt (thomRemainder I.1) (thomMonoLT_thomRemainder I.1) μ hm))

/-- Images of Davis–Wilson basis elements under `buToBSpincThom` are linearly independent. -/
theorem linearIndependent_buToBSpincThom : LinearIndependent (ZMod 2) (fun I : buIndex ↦
    buToBSpincThom (steenrodHopfQuotMap steenrodSubalgE1 (steenrodWord I.1.1))) := by
  classical
  let f : buIndex → MvPolynomial ℕ (ZMod 2) := fun I ↦
    bspincNormMap (buToBSpincThom (steenrodHopfQuotMap steenrodSubalgE1 (steenrodWord I.1.1)))
  suffices hf : LinearIndependent (ZMod 2) f from LinearIndependent.of_comp bspincNormMap hf
  rw [linearIndependent_iff']; intro s c hsum I hI; by_contra hcI
  let t : Finset buIndex := s.filter (fun J ↦ c J ≠ 0)
  have ht_ne : t.Nonempty := ⟨I, Finset.mem_filter.mpr ⟨hI, hcI⟩⟩
  have htsum : ∑ J ∈ t, f J = 0 := by
    have hsplit : ∑ J ∈ t, c J • f J = ∑ J ∈ s, c J • f J :=
      Finset.sum_subset (Finset.filter_subset _ s) fun J hJs hJt ↦ by
        rw [show c J = 0 from by_contra fun hcJ ↦ hJt (Finset.mem_filter.mpr ⟨hJs, hcJ⟩),
          zero_smul]
    rw [hsum] at hsplit; rw [← hsplit]; refine Finset.sum_congr rfl fun J hJt ↦ ?_
    rw [(by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (c J)
      |>.resolve_left (Finset.mem_filter.mp hJt).2, one_smul]
  obtain ⟨μ₀, hμ₀M, hmax⟩ := exists_max_thomMonoLT (t.image fun J : buIndex ↦ wordMonom J.1.1)
    (ht_ne.image _)
  obtain ⟨J₀, hJ₀t, hJ₀eq⟩ := Finset.mem_image.mp hμ₀M
  have hzero : (∑ J ∈ t, f J).coeff μ₀ = 0 := by rw [htsum]; simp
  have hsum1 : (∑ J ∈ t, f J).coeff μ₀ = 1 := by
    change (MvPolynomial.lcoeff (ZMod 2) μ₀) (∑ J ∈ t, f J) = 1
    rw [map_sum]; simp only [MvPolynomial.lcoeff_apply]
    rw [← Finset.add_sum_erase t (fun J ↦ (f J).coeff μ₀) hJ₀t,
      show (f J₀).coeff μ₀ = 1 from hJ₀eq ▸ coeff_wordMonom_bspincNormMap_buToBSpincThom J₀,
      Finset.sum_eq_zero fun J hJ ↦ ?_, add_zero]
    rw [Finset.mem_erase] at hJ
    have hlt := hmax _ (Finset.mem_image_of_mem _ hJ.2) fun heq ↦
      hJ.1 (Subtype.ext (wordMonom_injective_of_admissible (heq.trans hJ₀eq.symm)))
    rw [← hJ₀eq] at hlt ⊢; exact coeff_bspincNormMap_buToBSpincThom_eq_zero_of_thomMonoLT J hlt
  exact zero_ne_one (hzero.symm.trans hsum1)

/-- Davis–Wilson admissible Steenrod monomials are linearly independent in $H^*(bu)$. -/
theorem buBasis_linearIndependent : LinearIndependent (ZMod 2)
    (fun I : buIndex ↦ steenrodHopfQuotMap steenrodSubalgE1 (steenrodWord I.1.1)) :=
  LinearIndependent.of_comp (buToBSpincThom.restrictScalars (ZMod 2))
    linearIndependent_buToBSpincThom

/-- Every Davis–Wilson basis element `[Sq^I]` (`I : buIndex`) is nonzero in $H^*(bu)$. -/
theorem buBasis_ne_zero (I : buIndex) :
    steenrodHopfQuotMap steenrodSubalgE1 (steenrodWord I.1.1) ≠ 0 :=
  buBasis_linearIndependent.ne_zero I

end Papers.arxiv_2401_06615
