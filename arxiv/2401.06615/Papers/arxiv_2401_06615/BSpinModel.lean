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

public import Papers.arxiv_2401_06615.ThomOrder

/-!
# Steenrod-Closed Ideals, $H^*(BSpin)$ Polynomial Model, and Thom $\mathcal{A}$-Module

Formalizes the $BSO$ and $BSpin$ Steenrod-closed relation ideals in $\Lambda_{\mathbb{F}_2}$,
the induced Thom $\mathcal{A}$-module $U \cdot H^*(BSpin)$ annihilated by $\mathcal{A}_1$, Wu's
formula for $\mathrm{Sq}^{2^k}(w_{2^k+1})$, the polynomial presentation
$H^*(BSpin) \cong \mathbb{F}_2[w_i : i \ge 4,\, i \ne 2^n+1]$ with vanishing of $w_3, w_5, w_9$
and nontriviality of $w_{17}$, and Thom-order compatibility.

## Source correspondence

`final.tex:548-592` (`arXiv:2401.06615`, NYJM 30 (2024), 513–520):
- Ideal presentations and $H^*(BSpin)$ (`final.tex:548-580`): `bsoRelIdeal`, `bspinGen`,
  `bspinRelIdeal`, `symmSteenrodSq_two_pow_w_two_pow_add_one`, `bspinDecompPoly`,
  `bspinRelIdeal_eq_span_bspinGen`, `bspinAlgEquiv`, `bspin_w3_eq_zero`, `bspin_w5_eq_zero`,
  `bspin_w9_eq_zero`, `bspin_w17_ne_zero`.
- Thom $\mathcal{A}$-module (`final.tex:587-592`): `bspinThomSubmodule`, `bspinThom`,
  `bspinThomMk`, `bspinThomClass`, `boToBSpinThom`, `thomMonoLT_bspinNorm`,
  `normLift_bspinAlgEquiv_symmWWord_of_boBasisPred`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2401_06615
open AlgebraicTopology PaperLib.AlgebraicTopology MvPolynomial DirectSum
open scoped AlgebraicTopology

/-! ### Part 1: Steenrod-Closed Ideals for $BSO$ and $BSpin$ -/

private lemma mem_ideal_span_symmSteenrodSq {S : Set (TauCeti.SymmetricFunction (ZMod 2))}
    (hS : ∀ a : ℕ, ∀ s ∈ S, symmSteenrodSq a s ∈ Ideal.span S) :
    ∀ a : ℕ, ∀ x ∈ Ideal.span S, symmSteenrodSq a x ∈ Ideal.span S := by
  suffices h : ∀ x ∈ Ideal.span S, ∀ a : ℕ, symmSteenrodSq a x ∈ Ideal.span S from
    fun a x hx ↦ h x hx a
  intro x hx; induction hx using Submodule.span_induction with
  | mem s hs => intro a; exact hS a s hs
  | zero => intro a; simp only [map_zero]; exact Ideal.zero_mem _
  | add x y _ _ hx hy => intro a; rw [map_add]; exact Ideal.add_mem _ (hx a) (hy a)
  | smul c x _ hx =>
    intro a; rw [smul_eq_mul, symmSteenrodSq_mul]
    exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (hx (a - i))

private lemma symmSteenrodSq_symmW_one_mem_span {S : Set (TauCeti.SymmetricFunction (ZMod 2))}
    (hw1 : symmW 1 ∈ S) (a : ℕ) : symmSteenrodSq a (symmW 1) ∈ Ideal.span S := by
  rcases lt_trichotomy a 1 with ha0 | rfl | ha1
  · rw [show a = 0 by omega, symmSteenrodSq_zero_apply]; exact Ideal.subset_span hw1
  · rw [symmSteenrodSq_symmW_self]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span hw1)
  · rw [symmSteenrodSq_symmW_gt ha1]; exact Ideal.zero_mem _

/-- Relation ideal $\langle w_1 \rangle \subseteq \Lambda_{\mathbb{F}_2}$ defining $H^*(BSO)$. -/
def bsoRelIdeal : Ideal (TauCeti.SymmetricFunction (ZMod 2)) := Ideal.span {symmW 1}

/-- Definitional unfolding of `bsoRelIdeal`. -/
lemma bsoRelIdeal_def : bsoRelIdeal = Ideal.span {symmW 1} := by rw [bsoRelIdeal]

/-- `bsoRelIdeal` is closed under all Steenrod operations `symmSteenrodSq a`. -/
theorem symmSteenrodSq_mem_bsoRelIdeal (a : ℕ) {x : TauCeti.SymmetricFunction (ZMod 2)}
    (hx : x ∈ bsoRelIdeal) : symmSteenrodSq a x ∈ bsoRelIdeal := by
  rw [bsoRelIdeal_def] at hx ⊢
  refine mem_ideal_span_symmSteenrodSq (fun b s hs ↦ ?_) a x hx
  rw [Set.mem_singleton_iff.mp hs]; exact symmSteenrodSq_symmW_one_mem_span (Set.mem_singleton _) b

/-- Iterated Steenrod classes $u_n = \mathrm{Sq}^{(2^{n-1}, \dots, 2, 1)}(w_2)$ in
$\Lambda_{\mathbb{F}_2}$. -/
def bspinGen : ℕ → TauCeti.SymmetricFunction (ZMod 2)
  | 0 => symmW 2
  | n + 1 => symmSteenrodSq (2 ^ n) (bspinGen n)

/-- Base value `bspinGen 0 = symmW 2`. -/
@[simp, grind =] theorem bspinGen_zero : bspinGen 0 = symmW 2 := by rw [bspinGen]

/-- Recursive step `bspinGen (n + 1) = symmSteenrodSq (2 ^ n) (bspinGen n)`. -/
@[simp, grind =] theorem bspinGen_succ (n : ℕ) :
    bspinGen (n + 1) = symmSteenrodSq (2 ^ n) (bspinGen n) := by rw [bspinGen]

/-- Definitional unfolding of `bspinGen`. -/
lemma bspinGen_def (n : ℕ) : bspinGen n =
    match n with | 0 => symmW 2 | k + 1 => symmSteenrodSq (2 ^ k) (bspinGen k) := by
  cases n <;> simp

/-- `bspinGen n` is Thom-homogeneous of weight $2^n + 1$. -/
@[simp] theorem isThomHomogeneous_bspinGen (n : ℕ) :
    IsThomHomogeneous (2 ^ n + 1) (bspinGen n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [bspinGen_succ, show 2 ^ (n + 1) + 1 = (2 ^ n + 1) + 2 ^ n by ring]
    exact isThomHomogeneous_symmSteenrodSq (2 ^ n) ih

/-- Relation ideal $\langle w_1, \mathcal{A} \cdot w_2 \rangle \subseteq \Lambda_{\mathbb{F}_2}$
defining $H^*(BSpin)$. -/
def bspinRelIdeal : Ideal (TauCeti.SymmetricFunction (ZMod 2)) :=
  Ideal.span (Set.insert (symmW 1)
    (Set.range fun θ : ModTwoSteenrodAlgebra ↦ symmModTwoSteenrodHom θ (symmW 2)))

/-- Definitional unfolding of `bspinRelIdeal`. -/
lemma bspinRelIdeal_def : bspinRelIdeal = Ideal.span (Set.insert (symmW 1)
    (Set.range fun θ : ModTwoSteenrodAlgebra ↦ symmModTwoSteenrodHom θ (symmW 2))) := by
  rw [bspinRelIdeal]

/-- `bspinRelIdeal` is closed under all Steenrod operations `symmSteenrodSq a`. -/
theorem symmSteenrodSq_mem_bspinRelIdeal (a : ℕ) {x : TauCeti.SymmetricFunction (ZMod 2)}
    (hx : x ∈ bspinRelIdeal) : symmSteenrodSq a x ∈ bspinRelIdeal := by
  rw [bspinRelIdeal_def] at hx ⊢
  refine mem_ideal_span_symmSteenrodSq (fun b s hs ↦ ?_) a x hx
  rcases hs with rfl | ⟨θ, rfl⟩
  · exact symmSteenrodSq_symmW_one_mem_span (Set.mem_insert _ _) b
  · rw [← symmModTwoSteenrodHom_steenrodSqGen, ← mul_apply_eq_comp, ← map_mul]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨steenrodSqGen b * θ, rfl⟩)

/-- `symmW 1 ∈ bspinRelIdeal`. -/
theorem symmW_one_mem_bspinRelIdeal : symmW 1 ∈ bspinRelIdeal :=
  bspinRelIdeal_def ▸ Ideal.subset_span (Set.mem_insert _ _)

/-- `symmW 2 ∈ bspinRelIdeal`. -/
theorem symmW_two_mem_bspinRelIdeal : symmW 2 ∈ bspinRelIdeal :=
  bspinRelIdeal_def ▸ Ideal.subset_span (Set.mem_insert_of_mem _ ⟨1, by simp⟩)

/-- `bspinGen n ∈ bspinRelIdeal` for all `n : ℕ`. -/
theorem bspinGen_mem_bspinRelIdeal (n : ℕ) : bspinGen n ∈ bspinRelIdeal := by
  induction n with
  | zero => rw [bspinGen_zero]; exact symmW_two_mem_bspinRelIdeal
  | succ n ih => rw [bspinGen_succ]; exact symmSteenrodSq_mem_bspinRelIdeal (2 ^ n) ih

/-- `bsoRelIdeal ≤ bspinRelIdeal`. -/
theorem bsoRelIdeal_le_bspinRelIdeal : bsoRelIdeal ≤ bspinRelIdeal := by
  rw [bsoRelIdeal_def, Ideal.span_le, Set.singleton_subset_iff]; exact symmW_one_mem_bspinRelIdeal

/-! ### Part 2: Thom $\mathcal{A}$-Module $U \cdot H^*(BSpin)$ -/

/-- Steenrod submodule $U \cdot I_{BSpin} \subseteq \mathrm{SymmetricThom}$. -/
def bspinThomSubmodule : Submodule ModTwoSteenrodAlgebra SymmetricThom :=
  thomIdealSubmodule bspinRelIdeal fun a _ hx ↦ symmSteenrodSq_mem_bspinRelIdeal a hx

/-- Definitional unfolding of `bspinThomSubmodule`. -/
lemma bspinThomSubmodule_def : bspinThomSubmodule =
    thomIdealSubmodule bspinRelIdeal fun a _ hx ↦ symmSteenrodSq_mem_bspinRelIdeal a hx := by
  rw [bspinThomSubmodule]

/-- Quotient Thom $\mathcal{A}$-module $U \cdot H^*(BSpin) = \mathrm{SymmetricThom} /
(U \cdot I_{BSpin})$. -/
abbrev bspinThom : Type := SymmetricThom ⧸ bspinThomSubmodule

/-- Quotient projection `SymmetricThom →ₗ[ModTwoSteenrodAlgebra] bspinThom`. -/
def bspinThomMk : SymmetricThom →ₗ[ModTwoSteenrodAlgebra] bspinThom := bspinThomSubmodule.mkQ

/-- Definitional unfolding of `bspinThomMk`. -/
lemma bspinThomMk_def : bspinThomMk = bspinThomSubmodule.mkQ := by rw [bspinThomMk]

/-- The Thom class $U \in U \cdot H^*(BSpin)$. -/
def bspinThomClass : bspinThom := bspinThomMk thomClass

/-- Definitional unfolding of `bspinThomClass`. -/
lemma bspinThomClass_def : bspinThomClass = bspinThomMk thomClass := by rw [bspinThomClass]

/-- Vanishing criterion in `bspinThom`: `bspinThomMk u = 0 ↔ u.toSymm ∈ bspinRelIdeal`. -/
@[simp, grind =] theorem bspinThomMk_eq_zero_iff {u : SymmetricThom} :
    bspinThomMk u = 0 ↔ u.toSymm ∈ bspinRelIdeal := by
  rw [bspinThomMk_def, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    bspinThomSubmodule_def, mem_thomIdealSubmodule_iff]

/-- $\mathrm{Sq}^1 \cdot U = 0$ in $U \cdot H^*(BSpin)$. -/
@[simp] theorem steenrodSqGen_one_smul_bspinThomClass : steenrodSqGen 1 • bspinThomClass = 0 := by
  rw [bspinThomClass_def, ← map_smul, bspinThomMk_eq_zero_iff, smul_symmetricThom_eq,
    thomModTwoSteenrodHom_steenrodSqGen, thomSq_thomClass_eq, toSymm_thomMul, toSymm_thomClass,
    mul_one]
  exact symmW_one_mem_bspinRelIdeal

/-- $\mathrm{Sq}^2 \cdot U = 0$ in $U \cdot H^*(BSpin)$. -/
@[simp] theorem steenrodSqGen_two_smul_bspinThomClass : steenrodSqGen 2 • bspinThomClass = 0 := by
  rw [bspinThomClass_def, ← map_smul, bspinThomMk_eq_zero_iff, smul_symmetricThom_eq,
    thomModTwoSteenrodHom_steenrodSqGen, thomSq_thomClass_eq, toSymm_thomMul, toSymm_thomClass,
    mul_one]
  exact symmW_two_mem_bspinRelIdeal

/-- Left $\mathcal{A}$-linear map $\mathcal{A}//\mathcal{A}_1 \to U \cdot H^*(BSpin)$ sending
$[1] \mapsto U$. -/
def boToBSpinThom : a1Quot →ₗ[ModTwoSteenrodAlgebra] bspinThom :=
  steenrodHopfQuotDescend bspinThomClass fun _ hb hbAug ↦
    smul_eq_zero_of_mem_steenrodSubalgAn (n := 1) (fun k hk ↦ by interval_cases k <;> simp) hb hbAug

/-- `boToBSpinThom` sends `steenrodHopfQuotMap (steenrodSubalgAn 1) θ` to `θ • bspinThomClass`. -/
@[simp, grind =] theorem boToBSpinThom_mk (θ : ModTwoSteenrodAlgebra) :
    boToBSpinThom (steenrodHopfQuotMap (steenrodSubalgAn 1) θ) = θ • bspinThomClass := by
  rw [boToBSpinThom, steenrodHopfQuotDescend_mk]

/-! ### Part 3: Wu Formulas, Decomposability, and Ideal Presentation -/

private lemma coeff_eq_one_of_mem_support {σ : Type*} (p : MvPolynomial σ (ZMod 2))
    {μ : σ →₀ ℕ} (hμ : μ ∈ p.support) : p.coeff μ = 1 :=
  (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (p.coeff μ) |>.resolve_left
    (MvPolynomial.mem_support_iff.mp hμ)

private lemma mv_as_sum_monomial_one {σ : Type*} (p : MvPolynomial σ (ZMod 2)) :
    p = ∑ μ ∈ p.support, MvPolynomial.monomial μ (1 : ZMod 2) := by
  conv_lhs => rw [MvPolynomial.as_sum (p := p)]
  exact Finset.sum_congr rfl fun μ hμ ↦ by rw [coeff_eq_one_of_mem_support p hμ]

private lemma symm_monomial_eq_symmW_mul {ν : ℕ →₀ ℕ} {s : ℕ} (hs : ν s ≠ 0) :
    symmToMv.symm (MvPolynomial.monomial ν (1 : ZMod 2)) =
      symmW (s + 1) * symmToMv.symm (MvPolynomial.monomial (ν - Finsupp.single s 1) 1) := by
  apply symmToMv.injective
  rw [AlgEquiv.apply_symm_apply, map_mul, symmToMv_symmW_succ, AlgEquiv.apply_symm_apply,
    MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  congr 2; ext t
  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  by_cases h : s = t
  · subst h; simp only [↓reduceIte]; have := Nat.pos_of_ne_zero hs; omega
  · simp [h]

private lemma isThomHomogeneous_symm_monomial (μ : ℕ →₀ ℕ) :
    IsThomHomogeneous (thomWeight μ) (symmToMv.symm (MvPolynomial.monomial μ (1 : ZMod 2))) := by
  classical
  rw [isThomHomogeneous_iff, AlgEquiv.apply_symm_apply, MvPolynomial.support_monomial,
    ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero]
  intro ρ hρ; rw [Finset.mem_singleton.mp hρ]

/-- Wu's formula for $\mathrm{Sq}^{2^k}(w_{2^k + 1})$:
$\mathrm{Sq}^{2^k}(w_{2^k+1}) = w_{2^{k+1}+1} + \sum_{t=0}^{2^k-1} w_{2^k - t} w_{2^k + 1 + t}$. -/
theorem symmSteenrodSq_two_pow_w_two_pow_add_one (k : ℕ) :
    symmSteenrodSq (2 ^ k) (symmW (2 ^ k + 1)) =
      symmW (2 ^ (k + 1) + 1) +
        ∑ t ∈ Finset.range (2 ^ k), symmW (2 ^ k - t) * symmW (2 ^ k + 1 + t) := by
  have hkpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [symmSteenrodSq_symmW (by omega) (by omega), Finset.sum_range_succ]
  have hlast : wuBinom (2 ^ k + 1) (2 ^ k) (2 ^ k) •
      (symmW (2 ^ k - 2 ^ k) * symmW (2 ^ k + 1 + 2 ^ k)) = symmW (2 ^ (k + 1) + 1) := by
    rw [wuBinom_self_right (by omega), Nat.add_sub_cancel, Nat.choose_self, Nat.cast_one,
      one_smul, Nat.sub_self, symmW_zero, one_mul, show 2 ^ k + 1 + 2 ^ k = 2 ^ (k + 1) + 1 by ring]
  have hsum : ∑ t ∈ Finset.range (2 ^ k), wuBinom (2 ^ k + 1) (2 ^ k) t •
      (symmW (2 ^ k - t) * symmW (2 ^ k + 1 + t)) =
      ∑ t ∈ Finset.range (2 ^ k), symmW (2 ^ k - t) * symmW (2 ^ k + 1 + t) :=
    Finset.sum_congr rfl fun t _ ↦ by
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp
      · rw [wuBinom_of_pos _ _ ht, show 2 ^ k + 1 - 2 ^ k + (t - 1) = t by omega,
          Nat.choose_self, Nat.cast_one, one_smul]
  rw [hlast, hsum, add_comm]

private lemma directSum_of_cast {M : ℕ → Type*} [∀ i, AddCommMonoid (M i)] {i j : ℕ}
    (h : i = j) (x : M i) : DirectSum.of M j (h ▸ x) = DirectSum.of M i x := by subst h; rfl

private lemma exists_directSum_of_symm_monomial (μ : ℕ →₀ ℕ) :
    ∃ u : TauCeti.stableSymmetricSubmodule (ZMod 2) (thomWeight μ),
      symmToMv.symm (MvPolynomial.monomial μ 1) = DirectSum.of _ (thomWeight μ) u := by
  induction μ using Finsupp.induction with
  | zero =>
    refine ⟨thomWeight_zero.symm ▸ TauCeti.stableEsymm (ZMod 2) 0, ?_⟩
    rw [MvPolynomial.monomial_zero', map_one, map_one, directSum_of_cast, ← symmW_def, symmW_zero]
  | single_add r k μ' _ _ ih =>
    have hmul : symmToMv.symm (MvPolynomial.monomial (Finsupp.single r k + μ') 1) =
        symmW (r + 1) ^ k * symmToMv.symm (MvPolynomial.monomial μ' 1) := by
      apply symmToMv.injective
      simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial]
    have hpow : ∀ m : ℕ, ∃ v : TauCeti.stableSymmetricSubmodule (ZMod 2) (m * (r + 1)),
        symmW (r + 1) ^ m = DirectSum.of _ (m * (r + 1)) v := fun m ↦ by
      induction m with
      | zero => exact ⟨(zero_mul (r + 1)).symm ▸ TauCeti.stableEsymm (ZMod 2) 0,
          by rw [pow_zero, directSum_of_cast, ← symmW_def, symmW_zero]⟩
      | succ m ihpow =>
        obtain ⟨v, hv⟩ := ihpow
        refine ⟨(by ring : m * (r + 1) + (r + 1) = (m + 1) * (r + 1)) ▸
            TauCeti.stableSymmetricMul (ZMod 2) (m * (r + 1)) (r + 1) v
              (TauCeti.stableEsymm (ZMod 2) (r + 1)), ?_⟩
        rw [pow_succ, hv, symmW_def, DirectSum.of_mul_of,
          TauCeti.gMul_mul_stableSymmetricSubmodule, directSum_of_cast]
    obtain ⟨v, hv⟩ := hpow k; obtain ⟨w, hw⟩ := ih
    rw [thomWeight_add, thomWeight_single]
    refine ⟨TauCeti.stableSymmetricMul (ZMod 2) (k * (r + 1)) (thomWeight μ') v w, ?_⟩
    rw [hmul, hv, hw, DirectSum.of_mul_of, TauCeti.gMul_mul_stableSymmetricSubmodule]

private lemma exists_directSum_of_isThomHomogeneous {d : ℕ}
    {f : TauCeti.SymmetricFunction (ZMod 2)} (hf : IsThomHomogeneous d f) :
    ∃ u : TauCeti.stableSymmetricSubmodule (ZMod 2) d, f = DirectSum.of _ d u := by
  classical
  have has : f = ∑ μ ∈ (symmToMv f).support, symmToMv.symm (MvPolynomial.monomial μ 1) := by
    apply symmToMv.injective; rw [map_sum]
    conv_lhs => rw [mv_as_sum_monomial_one (symmToMv f)]
    exact Finset.sum_congr rfl fun μ _ ↦ (AlgEquiv.apply_symm_apply _ _).symm
  choose u hu using exists_directSum_of_symm_monomial
  refine ⟨∑ μ ∈ (symmToMv f).support, if h : thomWeight μ = d then h ▸ u μ else 0, ?_⟩
  rw [map_sum]; conv_lhs => rw [has]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  split_ifs with h
  · exact (hu μ).trans (directSum_of_cast h _).symm
  · exact absurd ((isThomHomogeneous_iff d f).mp hf μ hμ) h

/-- Unstability vanishing for Thom-homogeneous functions: if `IsThomHomogeneous d f` and `d < a`,
then `symmSteenrodSq a f = 0`. -/
theorem symmSteenrodSq_eq_zero_of_thomWeight_lt {d a : ℕ}
    {f : TauCeti.SymmetricFunction (ZMod 2)} (hf : IsThomHomogeneous d f) (h : d < a) :
    symmSteenrodSq a f = 0 := by
  obtain ⟨u, rfl⟩ := exists_directSum_of_isThomHomogeneous hf; exact symmSteenrodSq_of_gt u h

/-- Self-square on Thom-homogeneous functions: if `IsThomHomogeneous d f`, then
`symmSteenrodSq d f = f * f`. -/
theorem symmSteenrodSq_eq_mul_self_of_isThomHomogeneous {d : ℕ}
    {f : TauCeti.SymmetricFunction (ZMod 2)} (hf : IsThomHomogeneous d f) :
    symmSteenrodSq d f = f * f := by
  obtain ⟨u, rfl⟩ := exists_directSum_of_isThomHomogeneous hf; exact symmSteenrodSq_self d u

/-- Decomposable polynomial remainder `bspinDecompPoly n` satisfying
`symmToMv (bspinGen n) = MvPolynomial.X (2 ^ n) + bspinDecompPoly n`. -/
def bspinDecompPoly (n : ℕ) : MvPolynomial ℕ (ZMod 2) :=
  symmToMv (bspinGen n) - MvPolynomial.X (2 ^ n)

/-- Definitional unfolding of `bspinDecompPoly`. -/
lemma bspinDecompPoly_def (n : ℕ) :
    bspinDecompPoly n = symmToMv (bspinGen n) - MvPolynomial.X (2 ^ n) := by rw [bspinDecompPoly]

/-- Exact splitting `symmToMv (bspinGen n) = MvPolynomial.X (2 ^ n) + bspinDecompPoly n`. -/
theorem symmToMv_bspinGen (n : ℕ) :
    symmToMv (bspinGen n) = MvPolynomial.X (2 ^ n) + bspinDecompPoly n := by
  rw [bspinDecompPoly_def, add_sub_cancel]

/-- Every monomial in `bspinDecompPoly n` has Thom weight $2^n + 1$. -/
theorem isThomHomogeneous_bspinDecompPoly (n : ℕ) :
    IsThomHomogeneous (2 ^ n + 1) (symmToMv.symm (bspinDecompPoly n)) := by
  rw [bspinDecompPoly_def, map_sub, AlgEquiv.symm_apply_apply, symmToMv_symm_X]
  exact (isThomHomogeneous_bspinGen n).sub (isThomHomogeneous_symmW _)

/-- Every monomial `μ ∈ (bspinDecompPoly n).support` has `thomWeight μ = 2 ^ n + 1`. -/
theorem thomWeight_of_mem_bspinDecompPoly (n : ℕ) {μ : ℕ →₀ ℕ}
    (hμ : μ ∈ (bspinDecompPoly n).support) : thomWeight μ = 2 ^ n + 1 := by
  have h := (isThomHomogeneous_iff _ _).mp (isThomHomogeneous_bspinDecompPoly n)
  rw [AlgEquiv.apply_symm_apply] at h; exact h μ hμ

private lemma two_le_deg_of_mul_pos {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {x y : TauCeti.SymmetricFunction (ZMod 2)}
    (hx : IsThomHomogeneous d₁ x) (hy : IsThomHomogeneous d₂ y) :
    ∀ μ ∈ (symmToMv (x * y)).support, 2 ≤ μ.sum (fun _ k ↦ k) := by
  classical
  have h1 : ∀ {ν : ℕ →₀ ℕ}, ν ≠ 0 → 1 ≤ ν.sum (fun _ k ↦ k) := fun hν ↦ by
    obtain ⟨r, hr⟩ := DFunLike.ne_iff.mp hν
    exact le_trans (Nat.pos_of_ne_zero hr)
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hr))
  intro μ hμ; rw [map_mul] at hμ
  obtain ⟨μ₁, hμ₁, μ₂, hμ₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hμ)
  have hne₁ : μ₁ ≠ 0 := fun h ↦ by
    have := (isThomHomogeneous_iff d₁ x).mp hx μ₁ hμ₁; rw [h, thomWeight_zero] at this; omega
  have hne₂ : μ₂ ≠ 0 := fun h ↦ by
    have := (isThomHomogeneous_iff d₂ y).mp hy μ₂ hμ₂; rw [h, thomWeight_zero] at this; omega
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  exact add_le_add (h1 hne₁) (h1 hne₂)

private lemma bspinDecompPoly_props (n : ℕ) :
    (∀ μ ∈ (bspinDecompPoly n).support, ∀ r, μ r ≠ 0 → r < 2 ^ n) ∧
    (∀ μ ∈ (bspinDecompPoly n).support, 2 ≤ μ.sum (fun _ k ↦ k)) := by
  classical
  induction n with
  | zero =>
    have h0 : bspinDecompPoly 0 = 0 := by
      rw [bspinDecompPoly_def, bspinGen_zero, pow_zero, symmToMv_symmW_succ, sub_self]
    simp [h0]
  | succ n ih =>
    have hsplit : bspinDecompPoly (n + 1) =
        (∑ t ∈ Finset.range (2 ^ n), symmToMv (symmW (2 ^ n - t) * symmW (2 ^ n + 1 + t))) +
        symmToMv (symmSteenrodSq (2 ^ n) (symmToMv.symm (bspinDecompPoly n))) := by
      have hgn : bspinGen n = symmW (2 ^ n + 1) + symmToMv.symm (bspinDecompPoly n) := by
        apply symmToMv.injective; rw [map_add, symmToMv_bspinGen, symmToMv_symmW_succ,
          AlgEquiv.apply_symm_apply]
      rw [bspinDecompPoly_def, bspinGen_succ, hgn, map_add, map_add,
        symmSteenrodSq_two_pow_w_two_pow_add_one, map_add, symmToMv_symmW_succ, add_assoc,
        add_sub_cancel_left, map_sum]
    refine ⟨fun μ hμ r hr ↦ ?_, fun μ hμ ↦ ?_⟩ <;> rw [hsplit] at hμ <;>
      rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with h | h
    · obtain ⟨t, ht, hμt⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum h)
      have ht_lt : t < 2 ^ n := Finset.mem_range.mp ht
      rw [map_mul, symmToMv_symmW_of_pos (by omega), symmToMv_symmW_of_pos (by omega),
        MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
        MvPolynomial.support_monomial, ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero,
        Finset.mem_singleton] at hμt
      subst hμt
      rw [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Finsupp.single_apply] at hr
      split_ifs at hr <;> omega
    · have hb : ∀ ν ∈ (symmToMv (symmToMv.symm (bspinDecompPoly n))).support,
          ∀ s, ν s ≠ 0 → s + 1 ≤ 2 ^ n := by
        rw [AlgEquiv.apply_symm_apply]; exact fun ν hν s hs ↦ Nat.succ_le_of_lt (ih.1 ν hν s hs)
      have hlt := vars_lt_two_mul_of_symmSteenrodSq (2 ^ n) hb μ h r hr
      rw [show 2 * 2 ^ n = 2 ^ (n + 1) by ring] at hlt; omega
    · obtain ⟨t, ht, hμt⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum h)
      have ht_lt : t < 2 ^ n := Finset.mem_range.mp ht
      exact two_le_deg_of_mul_pos (by omega) (by omega)
        (isThomHomogeneous_symmW _) (isThomHomogeneous_symmW _) μ hμt
    · conv_lhs at h => rw [mv_as_sum_monomial_one (bspinDecompPoly n)]
      rw [map_sum, map_sum, map_sum] at h
      obtain ⟨ν, hν, hμν⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum h)
      have hdeg2 : 2 ≤ ν.sum (fun _ k ↦ k) := ih.2 ν hν
      obtain ⟨s, hs⟩ : ∃ s, ν s ≠ 0 := by
        by_contra hnone; push Not at hnone
        have hν0 : ν = 0 := Finsupp.ext hnone; rw [hν0] at hdeg2; simp at hdeg2
      have htail_ne : ν - Finsupp.single s 1 ≠ 0 := fun h0 ↦ by
        have hsum : ν.sum (fun _ k ↦ k) = 1 := by
          have : ν = Finsupp.single s 1 := by
            ext t; have hcon := DFunLike.congr_fun h0 t
            simp only [Finsupp.tsub_apply, Finsupp.zero_apply, Finsupp.single_apply] at hcon ⊢
            by_cases hts : s = t
            · subst hts; simp only [↓reduceIte] at hcon ⊢; have := Nat.pos_of_ne_zero hs; omega
            · simp only [hts, ↓reduceIte] at hcon ⊢; omega
          rw [this, Finsupp.sum_single_index]; rfl
        omega
      have htw_pos : 0 < thomWeight (ν - Finsupp.single s 1) :=
        Nat.pos_of_ne_zero (mt (thomWeight_eq_zero_iff _).mp htail_ne)
      rw [symm_monomial_eq_symmW_mul hs, symmSteenrodSq_mul, map_sum] at hμν
      obtain ⟨i, _, hμi⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hμν)
      have hs1 : 0 < s + 1 := Nat.succ_pos s
      exact two_le_deg_of_mul_pos (by omega) (by omega)
        (isThomHomogeneous_symmSteenrodSq i (isThomHomogeneous_symmW (s + 1)))
        (isThomHomogeneous_symmSteenrodSq (2 ^ n - i) (isThomHomogeneous_symm_monomial _)) μ hμi

/-- Every variable `r` occurring in `bspinDecompPoly n` satisfies `r < 2 ^ n`. -/
theorem vars_lt_bspinDecompPoly (n : ℕ) :
    ∀ μ ∈ (bspinDecompPoly n).support, ∀ r, μ r ≠ 0 → r < 2 ^ n := (bspinDecompPoly_props n).1

/-- Every monomial in `bspinDecompPoly n` is decomposable (`μ.sum (fun _ k ↦ k) ≥ 2`). -/
theorem two_le_deg_bspinDecompPoly (n : ℕ) :
    ∀ μ ∈ (bspinDecompPoly n).support, 2 ≤ μ.sum (fun _ k ↦ k) := (bspinDecompPoly_props n).2

/-- Frobenius Cartan identity for Steenrod squares on squares:
$\mathrm{Sq}^a(x^2) = (\mathrm{Sq}^{a/2} x)^2$ for $a$ even, and $0$ for $a$ odd. -/
theorem symmSteenrodSq_mul_self (a : ℕ) (x : TauCeti.SymmetricFunction (ZMod 2)) :
    symmSteenrodSq a (x * x) =
      if Even a then symmSteenrodSq (a / 2) x * symmSteenrodSq (a / 2) x else 0 := by
  classical
  let f : ℕ → TauCeti.SymmetricFunction (ZMod 2) :=
    fun i ↦ symmSteenrodSq i x * symmSteenrodSq (a - i) x
  have hsym : ∀ i ≤ a, f (a - i) = f i := fun i hi ↦ by
    dsimp only [f]; rw [show a - (a - i) = i by omega, mul_comm]
  have hsplit1 := (Finset.sum_filter_add_sum_filter_not (Finset.range (a + 1))
    (fun i ↦ 2 * i = a) f).symm
  have hsplit2 := (Finset.sum_filter_add_sum_filter_not
    ((Finset.range (a + 1)).filter fun i ↦ 2 * i ≠ a) (fun i ↦ 2 * i < a) f).symm
  have hpair : ∑ i ∈ ((Finset.range (a + 1)).filter fun i ↦ 2 * i ≠ a).filter (fun i ↦ 2 * i < a),
      f i = ∑ i ∈ ((Finset.range (a + 1)).filter fun i ↦ 2 * i ≠ a).filter
        (fun i ↦ ¬ 2 * i < a), f i := by
    refine Finset.sum_bij' (fun i _ ↦ a - i) (fun i _ ↦ a - i) ?_ ?_ ?_ ?_ ?_ <;>
      intro i hi <;> simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    · exact ⟨⟨by omega, by omega⟩, by omega⟩
    · exact ⟨⟨by omega, by omega⟩, by omega⟩
    · omega
    · omega
    · exact (hsym i (by omega)).symm
  have hrest : ∑ i ∈ (Finset.range (a + 1)).filter fun i ↦ 2 * i ≠ a, f i = 0 := by
    rw [hsplit2, ← hpair, zmod2_add_self]
  rw [symmSteenrodSq_mul]; change ∑ i ∈ Finset.range (a + 1), f i = _
  rw [hsplit1, hrest, add_zero]
  split_ifs with hev
  · obtain ⟨c, rfl⟩ := hev
    have hfilt : (Finset.range (c + c + 1)).filter (fun i ↦ 2 * i = c + c) = {c} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
    rw [hfilt, Finset.sum_singleton]; dsimp only [f]
    rw [show c + c - c = c by omega, show (c + c) / 2 = c by omega]
  · have hfilt : (Finset.range (a + 1)).filter (fun i ↦ 2 * i = a) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
      intro _ h2; exact hev ⟨i, by omega⟩
    rw [hfilt, Finset.sum_empty]

private def symmSteenrodWord :
    List ℕ → TauCeti.SymmetricFunction (ZMod 2) → TauCeti.SymmetricFunction (ZMod 2)
  | [], x => x
  | a :: L', x => symmSteenrodSq a (symmSteenrodWord L' x)

private lemma symmSteenrodWord_append (A B : List ℕ) (x : TauCeti.SymmetricFunction (ZMod 2)) :
    symmSteenrodWord (A ++ B) x = symmSteenrodWord A (symmSteenrodWord B x) := by
  induction A <;> simp [symmSteenrodWord, *]

private lemma symmSteenrodWord_mul_self (L : List ℕ) (x : TauCeti.SymmetricFunction (ZMod 2)) :
    symmSteenrodWord L (x * x) = if ∀ b ∈ L, Even b then
      symmSteenrodWord (L.map (· / 2)) x * symmSteenrodWord (L.map (· / 2)) x else 0 := by
  classical
  induction L with
  | nil => simp [symmSteenrodWord]
  | cons a L' ih =>
    rw [symmSteenrodWord, ih]
    by_cases hL' : ∀ b ∈ L', Even b
    · by_cases ha : Even a
      · have hall : ∀ b ∈ a :: L', Even b := fun b hb ↦
          (List.mem_cons.mp hb).elim (· ▸ ha) (hL' b)
        rw [ite_eq_left hL', ite_eq_left hall, symmSteenrodSq_mul_self, ite_eq_left ha]
        rfl
      · have hnot : ¬ ∀ b ∈ a :: L', Even b := fun h ↦ ha (h a List.mem_cons_self)
        rw [ite_eq_left hL', ite_eq_right hnot, symmSteenrodSq_mul_self, ite_eq_right ha]
    · have hnot : ¬ ∀ b ∈ a :: L', Even b := fun h ↦
        hL' fun b hb ↦ h b (List.mem_cons_of_mem a hb)
      rw [ite_eq_right hL', ite_eq_right hnot, map_zero]

private def dyadicSuffix : ℕ → List ℕ | 0 => [] | m + 1 => 2 ^ m :: dyadicSuffix m

private lemma dyadicSuffix_admissible (m : ℕ) : IsAdmissibleMultiIndex 2 (dyadicSuffix m) := by
  induction m with
  | zero => exact isAdmissibleMultiIndex_nil 2
  | succ m ih =>
    cases m with
    | zero =>
      exact (isAdmissibleMultiIndex_singleton_iff 2 1).mpr ⟨Nat.one_pos, isAdmissibleMod_two 1⟩
    | succ k =>
      refine (isAdmissibleMultiIndex_cons_cons_iff 2 _ _ _).mpr
        ⟨Nat.two_pow_pos _, isAdmissibleMod_two _, ?_, ih⟩
      rw [isAdmissibleStep_iff, pow_succ']

private lemma bspinGen_eq_symmSteenrodWord (m : ℕ) :
    bspinGen m = symmSteenrodWord (dyadicSuffix m) (symmW 2) := by
  induction m <;> simp [bspinGen, dyadicSuffix, symmSteenrodWord, *]

private def splitRevDyadic : ℕ → List ℕ → Option (List ℕ × ℕ × ℕ)
  | _, [] => none
  | k, a :: R => if a = 2 ^ k then splitRevDyadic (k + 1) R else some (R, a, k)

private lemma splitRevDyadic_spec (k : ℕ) (R : List ℕ) :
    match splitRevDyadic k R with
    | none => R.reverse ++ dyadicSuffix k = dyadicSuffix (R.length + k)
    | some (R', a, m) =>
        R.reverse ++ dyadicSuffix k = R'.reverse ++ a :: dyadicSuffix m ∧ a ≠ 2 ^ m := by
  induction R generalizing k with
  | nil => simp [splitRevDyadic]
  | cons a R ih =>
    simp only [splitRevDyadic]; split_ifs with ha
    · subst ha; have ih' := ih (k + 1)
      cases h : splitRevDyadic (k + 1) R with
      | none =>
        rw [h] at ih'; simpa [dyadicSuffix, List.length_cons, Nat.add_assoc, Nat.add_comm 1 k]
          using ih'
      | some v => rcases v with ⟨R', b, m⟩; rw [h] at ih'; simpa [dyadicSuffix, List.append_assoc]
          using ih'
    · exact ⟨by simp, ha⟩

private lemma isAdmissible_half_of_even {L : List ℕ} (hL : IsAdmissibleMultiIndex 2 L)
    (heven : ∀ b ∈ L, Even b) : IsAdmissibleMultiIndex 2 (L.map (· / 2)) := by
  rw [isAdmissibleMultiIndex_iff] at hL ⊢
  refine ⟨fun x hx ↦ ?_, ?_, fun _ _ ↦ isAdmissibleMod_two _⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    have hpos := hL.1 b hb; obtain ⟨k, hk⟩ := heven b hb; omega
  · clear heven; induction L with
    | nil => simp
    | cons a L' ih =>
      rcases L' with _ | ⟨b, L''⟩
      · simp
      · have hchain := List.isChain_cons_cons.mp hL.2.1
        rw [isAdmissibleStep_iff] at hchain
        exact List.isChain_cons_cons.mpr ⟨by rw [isAdmissibleStep_iff]; dsimp only; omega,
          ih ⟨fun x hx ↦ hL.1 x (List.mem_cons_of_mem a hx), hchain.2,
            fun _ _ ↦ isAdmissibleMod_two _⟩⟩

private lemma isAdmissible_half_append_dyadic {L' : List ℕ} {m : ℕ}
    (hL : IsAdmissibleMultiIndex 2 (L' ++ (2 ^ m + 1) :: dyadicSuffix m))
    (heven : ∀ b ∈ L', Even b) :
    IsAdmissibleMultiIndex 2 (L'.map (· / 2) ++ dyadicSuffix m) := by
  have hL_pos := ((isAdmissibleMultiIndex_iff 2 _).mp hL).1
  have hL_chain := ((isAdmissibleMultiIndex_iff 2 _).mp hL).2.1
  rw [List.isChain_append] at hL_chain
  have hhalf := isAdmissible_half_of_even ((isAdmissibleMultiIndex_iff 2 L').mpr
    ⟨fun x hx ↦ hL_pos x (List.mem_append_left _ hx), hL_chain.1,
      fun _ _ ↦ isAdmissibleMod_two _⟩) heven
  have hds := dyadicSuffix_admissible m
  rw [isAdmissibleMultiIndex_iff] at hhalf hds ⊢
  refine ⟨fun x hx ↦ ?_, List.isChain_append.mpr ⟨hhalf.2.1, hds.2.1, fun x hx y hy ↦ ?_⟩,
    fun _ _ ↦ isAdmissibleMod_two _⟩
  · rcases List.mem_append.mp hx with h | h <;> [exact hhalf.1 x h; exact hds.1 x h]
  · rw [List.getLast?_map] at hx; obtain ⟨x₀, hx₀, rfl⟩ := Option.mem_map.mp hx
    have hstep : 2 * (2 ^ m + 1) ≤ x₀ := hL_chain.2.2 x₀ hx₀ (2 ^ m + 1) rfl
    cases m with
    | zero => simp [dyadicSuffix] at hy
    | succ k =>
      have hyk : y = 2 ^ k := by simpa [dyadicSuffix] using hy.symm
      subst hyk; rw [isAdmissibleStep_iff]; have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega

/-- Ideal presentation $I_{BSpin} = \langle w_1, u_0, u_1, u_2, \dots \rangle$. -/
theorem bspinRelIdeal_eq_span_bspinGen :
    bspinRelIdeal = Ideal.span (Set.insert (symmW 1) (Set.range bspinGen)) := by
  apply le_antisymm
  · let J : Ideal (TauCeti.SymmetricFunction (ZMod 2)) :=
      Ideal.span (Set.insert (symmW 1) (Set.range bspinGen))
    have hword : ∀ n : ℕ, ∀ I : AdmissibleSqIndex, I.1.length ≤ n →
        symmSteenrodWord I.1 (symmW 2) ∈ J := by
      intro n; induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro I _
        have hspec := splitRevDyadic_spec 0 I.1.reverse
        cases hs : splitRevDyadic 0 I.1.reverse with
        | none =>
          rw [hs] at hspec
          have heq : I.1 = dyadicSuffix I.1.length := by simpa [dyadicSuffix] using hspec
          rw [heq, ← bspinGen_eq_symmSteenrodWord]
          exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨I.1.length, rfl⟩)
        | some v =>
          rcases v with ⟨R', a, m⟩; rw [hs] at hspec
          have hsplit : I.1 = R'.reverse ++ a :: dyadicSuffix m := by
            simpa [dyadicSuffix] using hspec.1
          have hne : a ≠ 2 ^ m := hspec.2
          have hadm_pos := ((isAdmissibleMultiIndex_iff 2 I.1).mp I.2).1
          have hadm_chain := ((isAdmissibleMultiIndex_iff 2 I.1).mp I.2).2.1
          have ha_ge : 2 ^ m + 1 ≤ a := by
            cases m with
            | zero =>
              have hpos : 0 < a := hadm_pos a (by rw [hsplit]; simp)
              rw [pow_zero] at hne ⊢; omega
            | succ k =>
              rw [hsplit, dyadicSuffix, List.isChain_append] at hadm_chain
              have hstep : 2 * 2 ^ k ≤ a := (List.isChain_cons_cons.mp hadm_chain.2.1).1
              have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
              omega
          rw [hsplit, symmSteenrodWord_append, symmSteenrodWord, ← bspinGen_eq_symmSteenrodWord]
          rcases eq_or_lt_of_le ha_ge with rfl | hgt
          · rw [symmSteenrodSq_eq_mul_self_of_isThomHomogeneous (isThomHomogeneous_bspinGen m),
              symmSteenrodWord_mul_self]
            split_ifs with heven
            · have hsub := isAdmissible_half_append_dyadic (hsplit ▸ I.2) heven
              have hdslen : ∀ k, (dyadicSuffix k).length = k := fun k ↦ by
                induction k <;> simp [dyadicSuffix, *]
              have hsub_len : (R'.reverse.map (· / 2) ++ dyadicSuffix m).length < n := by
                have hL : I.1.length = R'.reverse.length + (m + 1) := by
                  rw [hsplit]; simp [hdslen]
                simp only [List.length_append, List.length_map, hdslen]; omega
              have hmem := ih (R'.reverse.map (· / 2) ++ dyadicSuffix m).length hsub_len
                ⟨R'.reverse.map (· / 2) ++ dyadicSuffix m, hsub⟩ le_rfl
              rw [symmSteenrodWord_append, ← bspinGen_eq_symmSteenrodWord] at hmem
              exact Ideal.mul_mem_left J _ hmem
            · exact Ideal.zero_mem J
          · rw [symmSteenrodSq_eq_zero_of_thomWeight_lt (isThomHomogeneous_bspinGen m) hgt]
            have h0 : ∀ A : List ℕ, symmSteenrodWord A 0 = 0 := fun A ↦ by
              induction A <;> simp [symmSteenrodWord, *]
            rw [h0]; exact Ideal.zero_mem J
    rw [bspinRelIdeal_def, Ideal.span_le]; rintro x (rfl | ⟨θ, rfl⟩)
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · have hθ : θ ∈ (⊤ : Submodule (ZMod 2) ModTwoSteenrodAlgebra) := trivial
      rw [← span_admissibleSqIndex_steenrodWord_eq_top] at hθ
      induction hθ using Submodule.span_induction with
      | mem _ hI =>
        obtain ⟨I, rfl⟩ := hI; dsimp only
        have hsw : symmModTwoSteenrodHom (steenrodWord I.1) (symmW 2) =
            symmSteenrodWord I.1 (symmW 2) := by
          induction I.1 with
          | nil => simp [symmSteenrodWord]
          | cons a L ihL =>
            rw [steenrodWord_cons, map_mul, mul_apply_eq_comp, symmModTwoSteenrodHom_steenrodSqGen,
              ihL]; rfl
        rw [hsw]; exact hword I.1.length I le_rfl
      | zero => simp
      | add _ _ _ _ hx hy => simp only [map_add, LinearMap.add_apply]; exact Ideal.add_mem J hx hy
      | smul c _ _ hx =>
        simp only [map_smul, LinearMap.smul_apply]; rw [Algebra.smul_def]
        exact Ideal.mul_mem_left J _ hx
  · rw [Ideal.span_le]; rintro x (rfl | ⟨n, rfl⟩)
    · exact symmW_one_mem_bspinRelIdeal
    · exact bspinGen_mem_bspinRelIdeal n

/-! ### Part 4: Polynomial Ring $H^*(BSpin)$ and Specific Stiefel–Whitney Evaluations -/

/-- Index subtype $\{i \in \mathbb{N} \mid 4 \le i \land \neg\,\mathrm{isPowTwoAddOne}(i)\}$ for
polynomial generators of $H^*(BSpin)$. -/
abbrev BSpinIndex : Type := {i : ℕ // 4 ≤ i ∧ ¬ isPowTwoAddOne i}

private lemma algHom_aeval_mv {σ A B : Type*} [CommRing A] [CommRing B] [Algebra (ZMod 2) A]
    [Algebra (ZMod 2) B] (g : A →ₐ[ZMod 2] B) (f : σ → A) (p : MvPolynomial σ (ZMod 2)) :
    g (MvPolynomial.aeval f p) = MvPolynomial.aeval (fun s ↦ g (f s)) p := by
  rw [← AlgHom.comp_apply]; congr 1; exact MvPolynomial.algHom_ext fun r ↦ by simp

private lemma aeval_congr_vars {R : Type*} [CommSemiring R] [Algebra (ZMod 2) R]
    (p : MvPolynomial ℕ (ZMod 2)) {f g : ℕ → R}
    (h : ∀ μ ∈ p.support, ∀ s, μ s ≠ 0 → f s = g s) :
    MvPolynomial.aeval f p = MvPolynomial.aeval g p := by
  conv_lhs => rw [MvPolynomial.as_sum (p := p)]
  conv_rhs => rw [MvPolynomial.as_sum (p := p)]
  rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]; congr 1
  exact Finset.prod_congr rfl fun s hs ↦ by
    dsimp only; rw [h μ hμ s (Finsupp.mem_support_iff.mp hs)]

private lemma aeval_vars_pred {σ : Type*} {P : σ → Prop} {Q : ℕ → Prop}
    {f : ℕ → MvPolynomial σ (ZMod 2)}
    (hf : ∀ r, Q r → ∀ μ ∈ (f r).support, ∀ i, μ i ≠ 0 → P i)
    (p : MvPolynomial ℕ (ZMod 2)) (hp : ∀ ν ∈ p.support, ∀ r, ν r ≠ 0 → Q r) :
    ∀ μ ∈ (MvPolynomial.aeval f p).support, ∀ i, μ i ≠ 0 → P i := by
  classical
  have hmul : ∀ {A B : MvPolynomial σ (ZMod 2)},
      (∀ μ ∈ A.support, ∀ i, μ i ≠ 0 → P i) → (∀ μ ∈ B.support, ∀ i, μ i ≠ 0 → P i) →
      ∀ μ ∈ (A * B).support, ∀ i, μ i ≠ 0 → P i := fun hA hB μ hμ i hi ↦ by
    obtain ⟨μ₁, hμ₁, μ₂, hμ₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hμ)
    rw [Finsupp.coe_add, Pi.add_apply] at hi
    exact if hi₁ : μ₁ i = 0 then hB μ₂ hμ₂ i (by rwa [hi₁, zero_add] at hi) else hA μ₁ hμ₁ i hi₁
  have h1 : ∀ μ ∈ (1 : MvPolynomial σ (ZMod 2)).support, ∀ i, μ i ≠ 0 → P i := fun μ hμ i hi ↦ by
    rw [MvPolynomial.support_one, Finset.mem_singleton] at hμ; subst hμ; exact absurd rfl hi
  have hmon : ∀ ν : ℕ →₀ ℕ, (∀ r, ν r ≠ 0 → Q r) →
      ∀ μ ∈ (MvPolynomial.aeval f (MvPolynomial.monomial ν (1 : ZMod 2))).support,
        ∀ i, μ i ≠ 0 → P i := fun ν hν ↦ by
    induction ν using Finsupp.induction with
    | zero => simpa only [MvPolynomial.monomial_zero', map_one] using h1
    | single_add r k ν' hrm _ ih =>
      have hsplit : MvPolynomial.monomial (Finsupp.single r k + ν') (1 : ZMod 2) =
          MvPolynomial.X r ^ k * MvPolynomial.monomial ν' (1 : ZMod 2) := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      have hqr : Q r := hν r (by simp [Finsupp.notMem_support_iff.mp hrm, ‹k ≠ 0›])
      have hpow : ∀ m : ℕ, ∀ μ ∈ (f r ^ m).support, ∀ i, μ i ≠ 0 → P i := fun m ↦ by
        induction m with
        | zero => simpa only [pow_zero] using h1
        | succ m ihm => rw [pow_succ]; exact hmul ihm (hf r hqr)
      rw [hsplit, map_mul, map_pow, MvPolynomial.aeval_X]
      exact hmul (hpow k) (ih fun s hs ↦ hν s (by
        have hne : s ≠ r := fun h ↦ hrm (h ▸ Finsupp.mem_support_iff.mpr hs)
        simp [hne, hs]))
  have hp_eq := mv_as_sum_monomial_one p
  conv in MvPolynomial.aeval f p => rw [hp_eq]
  rw [map_sum]; intro μ hμ i hi
  obtain ⟨ν, hν, hμν⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hμ)
  exact hmon ν (hp ν hν) μ hμν i hi

private lemma not_bspinIndex_iff (r : ℕ) :
    (r = 0 ∨ r = 2 ^ Nat.log 2 r) ↔ ¬ (4 ≤ r + 1 ∧ ¬ isPowTwoAddOne (r + 1)) := by
  constructor
  · rintro (rfl | hpow) ⟨h4, hnot⟩
    · omega
    · rcases Nat.eq_zero_or_pos (Nat.log 2 r) with hl | hl
      · rw [hl, pow_zero] at hpow; omega
      · exact hnot (isPowTwoAddOne_iff.mpr ⟨Nat.log 2 r, hl, by omega⟩)
  · intro h; by_cases hr0 : r = 0
    · exact Or.inl hr0
    · right; by_cases h4 : 4 ≤ r + 1
      · obtain ⟨n, _, hn⟩ := isPowTwoAddOne_iff.mp (by_contra fun hnot ↦ h ⟨h4, hnot⟩)
        have hrn : r = 2 ^ n := by omega
        rw [hrn, Nat.log_pow (by omega)]
      · have : r = 1 ∨ r = 2 := by omega
        rcases this with rfl | rfl <;> decide

/-- Recursive assignment $X_r \mapsto w_{r+1} \in \mathbb{F}_2[w_i : i \ge 4,\, i \ne 2^n+1]$
mapping `w_1, w_2 ↦ 0` and reducing `w_{2^n+1}` via `bspinDecompPoly n`. -/
def bspinCoeffMap (r : ℕ) : MvPolynomial BSpinIndex (ZMod 2) :=
  if h0 : r = 0 then 0
  else if h : r = 2 ^ Nat.log 2 r then
    MvPolynomial.aeval (fun s ↦ if _ : s < r then bspinCoeffMap s else 0)
      (bspinDecompPoly (Nat.log 2 r))
  else
    MvPolynomial.X ⟨r + 1, by_contra fun hn ↦ ((not_bspinIndex_iff r).mpr hn).elim h0 h⟩
termination_by r
decreasing_by exact ‹s < r›

/-- `bspinCoeffMap 0 = 0` (image of $w_1$). -/
@[simp] theorem bspinCoeffMap_zero : bspinCoeffMap 0 = 0 := by rw [bspinCoeffMap]; simp

/-- `bspinCoeffMap (2 ^ n)` reduces via `bspinDecompPoly n` (image of $w_{2^n + 1}$). -/
theorem bspinCoeffMap_two_pow (n : ℕ) :
    bspinCoeffMap (2 ^ n) = MvPolynomial.aeval bspinCoeffMap (bspinDecompPoly n) := by
  rw [bspinCoeffMap]; split_ifs with h0 h
  · exact absurd h0 (Nat.two_pow_pos n).ne'
  · rw [Nat.log_pow (by omega)]
    exact aeval_congr_vars (bspinDecompPoly n) fun μ hμ s hs ↦ by
      split_ifs with hlt <;> [rfl; exact absurd (vars_lt_bspinDecompPoly n μ hμ s hs) hlt]
  · exact absurd (by rw [Nat.log_pow (by omega)]) h

/-- `bspinCoeffMap 1 = 0` (image of $w_2$). -/
@[simp] theorem bspinCoeffMap_one : bspinCoeffMap 1 = 0 := by
  have h0 : bspinDecompPoly 0 = 0 := by
    rw [bspinDecompPoly_def, bspinGen_zero, pow_zero, symmToMv_symmW_succ, sub_self]
  simpa [h0] using bspinCoeffMap_two_pow 0

private lemma bspinCoeffMap_eq_X {r : ℕ} (hr0 : r ≠ 0) (hpow : r ≠ 2 ^ Nat.log 2 r) :
    bspinCoeffMap r = MvPolynomial.X ⟨r + 1,
      by_contra fun hn ↦ ((not_bspinIndex_iff r).mpr hn).elim hr0 hpow⟩ := by
  rw [bspinCoeffMap]; split_ifs
  · exact absurd ‹r = 0› hr0
  · rfl

/-- For `i : BSpinIndex`, `bspinCoeffMap (i.1 - 1) = MvPolynomial.X i`. -/
@[simp] theorem bspinCoeffMap_sub_one (i : BSpinIndex) :
    bspinCoeffMap (i.1 - 1) = MvPolynomial.X i := by
  have hnot := mt (not_bspinIndex_iff (i.1 - 1)).mp (by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i.1)]; exact not_not.mpr i.2)
  push Not at hnot; rw [bspinCoeffMap_eq_X hnot.1 hnot.2]
  congr 1; exact Subtype.ext (Nat.sub_add_cancel (by omega))

private lemma bspinCoeffMap_vars_le (r : ℕ) :
    ∀ μ ∈ (bspinCoeffMap r).support, ∀ i : BSpinIndex, μ i ≠ 0 → i.1 ≤ r + 1 := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro μ hμ i hi
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [bspinCoeffMap_zero, MvPolynomial.support_zero] at hμ; simp at hμ
    · by_cases hpow : r = 2 ^ Nat.log 2 r
      · set n := Nat.log 2 r; have hrn : r = 2 ^ n := hpow
        rw [hrn, bspinCoeffMap_two_pow] at hμ
        exact aeval_vars_pred (P := fun j : BSpinIndex ↦ j.1 ≤ r + 1) (Q := fun s ↦ s < r)
          (fun s hs ν hν j hj ↦ le_trans (ih s hs ν hν j hj) (by omega))
          (bspinDecompPoly n) (fun ν hν s hs ↦ hrn ▸ vars_lt_bspinDecompPoly n ν hν s hs) μ hμ i hi
      · rw [bspinCoeffMap_eq_X hr0 hpow, MvPolynomial.support_X, Finset.mem_singleton] at hμ
        subst hμ; rw [Finsupp.single_apply] at hi
        split_ifs at hi with hji <;> [subst hji; exact absurd rfl hi]; rfl

private def symmToBSpinMv :
    TauCeti.SymmetricFunction (ZMod 2) →ₐ[ZMod 2] MvPolynomial BSpinIndex (ZMod 2) :=
  (MvPolynomial.aeval bspinCoeffMap).comp symmToMv.toAlgHom

private lemma symmToBSpinMv_mem_eq_zero {x : TauCeti.SymmetricFunction (ZMod 2)}
    (hx : x ∈ bspinRelIdeal) : symmToBSpinMv x = 0 := by
  rw [bspinRelIdeal_eq_span_bspinGen] at hx
  have hle : Ideal.span (Set.insert (symmW 1) (Set.range bspinGen)) ≤
      RingHom.ker symmToBSpinMv.toRingHom := by
    rw [Ideal.span_le]; rintro y (rfl | ⟨n, rfl⟩)
    · simp [symmToBSpinMv]
    · change symmToBSpinMv (bspinGen n) = 0
      rw [symmToBSpinMv, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, symmToMv_bspinGen, map_add,
        MvPolynomial.aeval_X, bspinCoeffMap_two_pow, zmod2_add_self]
  exact hle hx

/-- Forward algebra homomorphism `(SymmetricFunction (ZMod 2) ⧸ bspinRelIdeal) →ₐ[ZMod 2]
MvPolynomial BSpinIndex (ZMod 2)`. -/
def bspinToMvHom :
    (TauCeti.SymmetricFunction (ZMod 2) ⧸ bspinRelIdeal) →ₐ[ZMod 2]
      MvPolynomial BSpinIndex (ZMod 2) :=
  Ideal.Quotient.liftₐ bspinRelIdeal symmToBSpinMv fun _ hx ↦ symmToBSpinMv_mem_eq_zero hx

private lemma bspinToMvHom_mk (x : TauCeti.SymmetricFunction (ZMod 2)) :
    bspinToMvHom (Ideal.Quotient.mk bspinRelIdeal x) = symmToBSpinMv x := rfl

/-- Inverse algebra homomorphism `MvPolynomial BSpinIndex (ZMod 2) →ₐ[ZMod 2]
(SymmetricFunction (ZMod 2) ⧸ bspinRelIdeal)`. -/
def mvToBSpinHom :
    MvPolynomial BSpinIndex (ZMod 2) →ₐ[ZMod 2]
      (TauCeti.SymmetricFunction (ZMod 2) ⧸ bspinRelIdeal) :=
  MvPolynomial.aeval fun i : BSpinIndex ↦ Ideal.Quotient.mk bspinRelIdeal (symmW i.1)

private lemma mvToBSpinHom_bspinCoeffMap (r : ℕ) :
    mvToBSpinHom (bspinCoeffMap r) = Ideal.Quotient.mk bspinRelIdeal (symmW (r + 1)) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [bspinCoeffMap_zero, map_zero, zero_add, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
      exact symmW_one_mem_bspinRelIdeal
    · by_cases hpow : r = 2 ^ Nat.log 2 r
      · set n := Nat.log 2 r; have hrn : r = 2 ^ n := hpow
        have hmk : ∀ p : MvPolynomial ℕ (ZMod 2),
            Ideal.Quotient.mk bspinRelIdeal (symmToMv.symm p) =
              MvPolynomial.aeval (fun s ↦ Ideal.Quotient.mk bspinRelIdeal (symmW (s + 1))) p := by
          intro p; change ((Ideal.Quotient.mkₐ (ZMod 2) bspinRelIdeal).comp
            symmToMv.symm.toAlgHom) p = _; congr 1; exact MvPolynomial.algHom_ext fun s ↦ by simp
        rw [hrn, bspinCoeffMap_two_pow, algHom_aeval_mv]
        rw [aeval_congr_vars (bspinDecompPoly n) (fun μ hμ s hs ↦
          ih s (hrn ▸ vars_lt_bspinDecompPoly n μ hμ s hs))]
        rw [← hmk, bspinDecompPoly_def, map_sub, AlgEquiv.symm_apply_apply, symmToMv_symm_X,
          map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr (bspinGen_mem_bspinRelIdeal n), zero_sub,
          ← hrn]
        exact zmod2_eq_of_add_eq_zero (neg_add_cancel
          (Ideal.Quotient.mk bspinRelIdeal (symmW (r + 1))))
      · rw [bspinCoeffMap_eq_X hr0 hpow, mvToBSpinHom, MvPolynomial.aeval_X]

/-- Canonical $\mathbb{F}_2$-algebra isomorphism
$H^*(BSpin) \cong \mathbb{F}_2[w_i : i \ge 4,\, i \ne 2^n+1]$. -/
def bspinAlgEquiv :
    (TauCeti.SymmetricFunction (ZMod 2) ⧸ bspinRelIdeal) ≃ₐ[ZMod 2]
      MvPolynomial {i : ℕ // 4 ≤ i ∧ ¬ isPowTwoAddOne i} (ZMod 2) :=
  AlgEquiv.ofAlgHom bspinToMvHom mvToBSpinHom
    (MvPolynomial.algHom_ext fun i ↦ by
      rw [AlgHom.comp_apply, AlgHom.id_apply, mvToBSpinHom, MvPolynomial.aeval_X, bspinToMvHom_mk,
        symmToBSpinMv, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, symmToMv_symmW_of_pos (by omega),
        MvPolynomial.aeval_X, bspinCoeffMap_sub_one])
    (AlgHom.ext fun q ↦ by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [AlgHom.comp_apply, AlgHom.id_apply, bspinToMvHom_mk, symmToBSpinMv, AlgHom.comp_apply]
      conv_rhs => rw [← AlgEquiv.symm_apply_apply symmToMv f]
      change (mvToBSpinHom.comp (MvPolynomial.aeval bspinCoeffMap)) (symmToMv f) =
        ((Ideal.Quotient.mkₐ (ZMod 2) bspinRelIdeal).comp symmToMv.symm.toAlgHom) (symmToMv f)
      congr 1; exact MvPolynomial.algHom_ext fun r ↦ by simp [mvToBSpinHom_bspinCoeffMap])

/-- Evaluation of `bspinAlgEquiv` on `mk (symmW j)` when `0 < j`. -/
theorem bspinAlgEquiv_mk_symmW_of_pos {j : ℕ} (hj : 0 < j) :
    bspinAlgEquiv (Ideal.Quotient.mk bspinRelIdeal (symmW j)) = bspinCoeffMap (j - 1) := by
  change bspinToMvHom (Ideal.Quotient.mk bspinRelIdeal (symmW j)) = _
  rw [bspinToMvHom_mk, symmToBSpinMv, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    symmToMv_symmW_of_pos hj, MvPolynomial.aeval_X]

/-- `bspinAlgEquiv` sends `mk (symmW 1)` to `0`. -/
@[simp] theorem bspinAlgEquiv_mk_symmW_one :
    bspinAlgEquiv (Ideal.Quotient.mk bspinRelIdeal (symmW 1)) = 0 := by
  simp [bspinAlgEquiv_mk_symmW_of_pos Nat.one_pos]

/-- `bspinAlgEquiv` sends `mk (symmW 2)` to `0`. -/
@[simp] theorem bspinAlgEquiv_mk_symmW_two :
    bspinAlgEquiv (Ideal.Quotient.mk bspinRelIdeal (symmW 2)) = 0 := by
  simp [bspinAlgEquiv_mk_symmW_of_pos (by decide : 0 < 2)]

/-- `bspinAlgEquiv` reduces `mk (symmW (2 ^ n + 1))` via `bspinDecompPoly n`. -/
@[simp] theorem bspinAlgEquiv_mk_symmW_two_pow_add_one (n : ℕ) :
    bspinAlgEquiv (Ideal.Quotient.mk bspinRelIdeal (symmW (2 ^ n + 1))) =
      MvPolynomial.aeval bspinCoeffMap (bspinDecompPoly n) := by
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [bspinAlgEquiv_mk_symmW_of_pos (by omega), Nat.add_sub_cancel, bspinCoeffMap_two_pow]

/-- `bspinAlgEquiv` maps polynomial generators `symmW i` (`4 ≤ i ∧ ¬ isPowTwoAddOne i`) to
`MvPolynomial.X ⟨i, hi⟩`. -/
@[simp] theorem bspinAlgEquiv_mk_symmW_of_bspinIndex {i : ℕ} (hi : 4 ≤ i ∧ ¬ isPowTwoAddOne i) :
    bspinAlgEquiv (Ideal.Quotient.mk bspinRelIdeal (symmW i)) = MvPolynomial.X ⟨i, hi⟩ := by
  rw [bspinAlgEquiv_mk_symmW_of_pos (by omega)]; exact bspinCoeffMap_sub_one ⟨i, hi⟩

/-- Inverse evaluation `bspinAlgEquiv.symm (MvPolynomial.X i) = mk (symmW i.1)`. -/
@[simp] theorem bspinAlgEquiv_symm_X (i : BSpinIndex) :
    bspinAlgEquiv.symm (MvPolynomial.X i) = Ideal.Quotient.mk bspinRelIdeal (symmW i.1) := by
  rw [AlgEquiv.symm_apply_eq, bspinAlgEquiv_mk_symmW_of_bspinIndex i.2]

/-- `symmW 3 ∈ bspinRelIdeal`, hence $w_3 = 0$ in $H^*(BSpin)$. -/
@[simp] theorem bspin_w3_eq_zero : Ideal.Quotient.mk bspinRelIdeal (symmW 3) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have h1 := symmSteenrodSq_two_pow_w_two_pow_add_one 0
  simp only [pow_zero, Finset.range_one, Finset.sum_singleton, tsub_zero, add_zero, zero_add] at h1
  rw [show (2 : ℕ) ^ 1 + 1 = 3 by decide, show (1 : ℕ) + 1 = 2 by decide] at h1
  have hmem : symmSteenrodSq 1 (symmW 2) ∈ bspinRelIdeal := by
    simpa [bspinGen_zero] using bspinGen_mem_bspinRelIdeal 1
  rw [h1] at hmem
  simpa only [add_sub_cancel_right] using
    bspinRelIdeal.sub_mem hmem (Ideal.mul_mem_right (symmW 2) _ symmW_one_mem_bspinRelIdeal)

/-- `symmW 5 ∈ bspinRelIdeal`, hence $w_5 = 0$ in $H^*(BSpin)$. -/
@[simp] theorem bspin_w5_eq_zero : Ideal.Quotient.mk bspinRelIdeal (symmW 5) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have hg1 : bspinGen 1 = symmW 3 + symmW 1 * symmW 2 := by
    simpa [show (2 : ℕ) ^ 1 + 1 = 3 by decide] using symmSteenrodSq_two_pow_w_two_pow_add_one 0
  have hsq3 : symmSteenrodSq 2 (symmW 3) =
      symmW 5 + (symmW 2 * symmW 3 + symmW 1 * symmW 4) := by
    simpa [Finset.sum_range_succ, Finset.sum_range_one] using
      symmSteenrodSq_two_pow_w_two_pow_add_one 1
  have hbso : symmSteenrodSq 2 (symmW 1 * symmW 2) ∈ bspinRelIdeal :=
    bsoRelIdeal_le_bspinRelIdeal (symmSteenrodSq_mem_bsoRelIdeal 2
      (Ideal.mul_mem_right _ _ (bsoRelIdeal_def ▸ Ideal.subset_span (Set.mem_singleton _))))
  have hrem : symmW 2 * symmW 3 + symmW 1 * symmW 4 ∈ bspinRelIdeal :=
    Ideal.add_mem _ (Ideal.mul_mem_right _ _ symmW_two_mem_bspinRelIdeal)
      (Ideal.mul_mem_right _ _ symmW_one_mem_bspinRelIdeal)
  rw [show symmW 5 = bspinGen 2 - (symmW 2 * symmW 3 + symmW 1 * symmW 4) -
      symmSteenrodSq 2 (symmW 1 * symmW 2) by
      rw [bspinGen_succ, show (2 : ℕ) ^ 1 = 2 from rfl, hg1, map_add, hsq3]; abel]
  exact Ideal.sub_mem _ (Ideal.sub_mem _ (bspinGen_mem_bspinRelIdeal 2) hrem) hbso

/-- `symmW 9 ∈ bspinRelIdeal`, hence $w_9 = 0$ in $H^*(BSpin)$. -/
@[simp] theorem bspin_w9_eq_zero : Ideal.Quotient.mk bspinRelIdeal (symmW 9) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have hw3 : symmW 3 ∈ bspinRelIdeal := Ideal.Quotient.eq_zero_iff_mem.mp bspin_w3_eq_zero
  have hw5 : symmW 5 ∈ bspinRelIdeal := Ideal.Quotient.eq_zero_iff_mem.mp bspin_w5_eq_zero
  have hg1 : bspinGen 1 = symmW 3 + symmW 1 * symmW 2 := by
    simpa [show (2 : ℕ) ^ 1 + 1 = 3 by decide] using symmSteenrodSq_two_pow_w_two_pow_add_one 0
  have hsq3 : symmSteenrodSq 2 (symmW 3) =
      symmW 5 + symmW 2 * symmW 3 + symmW 1 * symmW 4 := by
    simpa [Finset.sum_range_succ, Finset.sum_range_one, add_assoc] using
      symmSteenrodSq_two_pow_w_two_pow_add_one 1
  have hbso : symmW 1 * symmW 4 + symmSteenrodSq 2 (symmW 1 * symmW 2) ∈ bsoRelIdeal :=
    Ideal.add_mem _ (Ideal.mul_mem_right _ _
      (bsoRelIdeal_def ▸ Ideal.subset_span (Set.mem_singleton _)))
      (symmSteenrodSq_mem_bsoRelIdeal 2
        (Ideal.mul_mem_right _ _ (bsoRelIdeal_def ▸ Ideal.subset_span (Set.mem_singleton _))))
  have h23 : symmSteenrodSq 4 (symmW 2 * symmW 3) ∈ bspinRelIdeal := by
    rw [symmSteenrodSq_mul]; refine Ideal.sum_mem _ fun i _ ↦ ?_
    rcases lt_trichotomy i 2 with hi | rfl | hi
    · interval_cases i
      · rw [symmSteenrodSq_zero_apply]; exact Ideal.mul_mem_right _ _ symmW_two_mem_bspinRelIdeal
      · rw [symmSteenrodSq_one_symmW (by decide)]
        exact Ideal.mul_mem_right _ _ (Ideal.add_mem _
          (Ideal.mul_mem_right _ _ symmW_one_mem_bspinRelIdeal) (by simpa using hw3))
    · rw [symmSteenrodSq_symmW_self]
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ symmW_two_mem_bspinRelIdeal)
    · rw [symmSteenrodSq_symmW_gt hi, zero_mul]; exact Ideal.zero_mem _
  have hsum5 : ∑ t ∈ Finset.range 4, symmW (4 - t) * symmW (5 + t) ∈ bspinRelIdeal := by
    refine Ideal.sum_mem _ fun t ht ↦ ?_; have ht4 : t < 4 := Finset.mem_range.mp ht
    interval_cases t <;> [exact Ideal.mul_mem_left _ _ hw5; exact Ideal.mul_mem_right _ _ hw3;
      exact Ideal.mul_mem_right _ _ symmW_two_mem_bspinRelIdeal;
      exact Ideal.mul_mem_right _ _ symmW_one_mem_bspinRelIdeal]
  rw [show symmW 9 = bspinGen 3 - ∑ t ∈ Finset.range 4, symmW (4 - t) * symmW (5 + t) -
      symmSteenrodSq 4 (symmW 2 * symmW 3) -
      symmSteenrodSq 4 (symmW 1 * symmW 4 + symmSteenrodSq 2 (symmW 1 * symmW 2)) by
      have hsq5 : symmSteenrodSq 4 (symmW 5) =
          symmW 9 + ∑ t ∈ Finset.range 4, symmW (4 - t) * symmW (5 + t) := by
        simpa using symmSteenrodSq_two_pow_w_two_pow_add_one 2
      have hg2 : bspinGen 2 = symmW 5 + symmW 2 * symmW 3 +
          (symmW 1 * symmW 4 + symmSteenrodSq 2 (symmW 1 * symmW 2)) := by
        rw [bspinGen_succ, show (2 : ℕ) ^ 1 = 2 from rfl, hg1, map_add, hsq3]; ring
      rw [bspinGen_succ, show (2 : ℕ) ^ 2 = 4 from rfl, hg2, map_add, map_add, hsq5]; abel]
  exact Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.sub_mem _ (bspinGen_mem_bspinRelIdeal 3) hsum5) h23)
    (bsoRelIdeal_le_bspinRelIdeal (symmSteenrodSq_mem_bsoRelIdeal 4 hbso))

/-- In $H^*(BSpin)$, $w_{17} \ne 0$ (nontriviality of $w_{2^{n+1}+1}$ for $n \ge 3$). -/
theorem bspin_w17_ne_zero : Ideal.Quotient.mk bspinRelIdeal (symmW 17) ≠ 0 := by
  have hi4 : 4 ≤ 4 ∧ ¬ isPowTwoAddOne 4 := ⟨le_rfl, by decide⟩
  have hi13 : 4 ≤ 13 ∧ ¬ isPowTwoAddOne 13 := ⟨by omega, by decide⟩
  let x4 : BSpinIndex := ⟨4, hi4⟩; let x13 : BSpinIndex := ⟨13, hi13⟩
  let μ₀ : BSpinIndex →₀ ℕ := Finsupp.single x4 1 + Finsupp.single x13 1
  have hne_coeff : ∀ {a b : ℕ} (ha : 4 ≤ a ∧ ¬ isPowTwoAddOne a)
      (hb : 4 ≤ b ∧ ¬ isPowTwoAddOne b), a ≠ 13 → b ≠ 13 →
      (bspinAlgEquiv (Ideal.Quotient.mk bspinRelIdeal (symmW a * symmW b))).coeff μ₀ = 0 := by
    intro a b ha hb ha13 hb13
    rw [map_mul, map_mul, bspinAlgEquiv_mk_symmW_of_bspinIndex ha,
      bspinAlgEquiv_mk_symmW_of_bspinIndex hb, MvPolynomial.X, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial, ite_eq_right_iff]
    intro h; have h13 := DFunLike.congr_fun h x13
    have hax : (⟨a, ha⟩ : BSpinIndex) ≠ x13 := fun e ↦ ha13 (congrArg Subtype.val e)
    have hbx : (⟨b, hb⟩ : BSpinIndex) ≠ x13 := fun e ↦ hb13 (congrArg Subtype.val e)
    simp [μ₀, x4, x13, hax, hbx] at h13
  have hcoeff_sum_t : ∀ t ∈ Finset.range 8, (bspinAlgEquiv (Ideal.Quotient.mk bspinRelIdeal
      (symmW (8 - t) * symmW (9 + t)))).coeff μ₀ = if t = 4 then 1 else 0 := by
    intro t ht; have ht8 : t < 8 := Finset.mem_range.mp ht
    interval_cases t
    · simp
    · rw [show 8 - 1 = 7 from rfl, show 9 + 1 = 10 from rfl]
      exact hne_coeff (a := 7) (b := 10) ⟨by omega, by decide⟩ ⟨by omega, by decide⟩
        (by decide) (by decide)
    · rw [show 8 - 2 = 6 from rfl, show 9 + 2 = 11 from rfl]
      exact hne_coeff (a := 6) (b := 11) ⟨by omega, by decide⟩ ⟨by omega, by decide⟩
        (by decide) (by decide)
    · simp
    · rw [map_mul, map_mul, bspinAlgEquiv_mk_symmW_of_bspinIndex hi4,
        bspinAlgEquiv_mk_symmW_of_bspinIndex hi13, MvPolynomial.X, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
      simp [μ₀, x4, x13]
    · simp
    · simp
    · simp
  have hrem_coeff : (bspinAlgEquiv (Ideal.Quotient.mk bspinRelIdeal
      (symmSteenrodSq 8 (symmToMv.symm (bspinDecompPoly 3))))).coeff μ₀ = 0 := by
    have hw123 : ∀ μ ∈ (bspinDecompPoly 3).support,
        (μ 0 ≠ 0 ∨ μ 1 ≠ 0 ∨ μ 2 ≠ 0) ∨ μ = Finsupp.single 3 1 + Finsupp.single 4 1 := by
      intro μ hμ; by_cases h012 : μ 0 ≠ 0 ∨ μ 1 ≠ 0 ∨ μ 2 ≠ 0
      · exact Or.inl h012
      · push Not at h012; right
        have hsup : μ.support ⊆ {3, 4, 5, 6, 7} := fun r hr ↦ by
          have hr8 : r < 8 := vars_lt_bspinDecompPoly 3 μ hμ r (Finsupp.mem_support_iff.mp hr)
          have hrn : r ≠ 0 ∧ r ≠ 1 ∧ r ≠ 2 :=
            ⟨fun h ↦ Finsupp.mem_support_iff.mp hr (h ▸ h012.1),
             fun h ↦ Finsupp.mem_support_iff.mp hr (h ▸ h012.2.1),
             fun h ↦ Finsupp.mem_support_iff.mp hr (h ▸ h012.2.2)⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        have hdeg := two_le_deg_bspinDecompPoly 3 μ hμ
        have hw := thomWeight_of_mem_bspinDecompPoly 3 hμ
        rw [Finsupp.sum, Finset.sum_subset hsup (fun r _ hr ↦ Finsupp.notMem_support_iff.mp hr)]
          at hdeg
        rw [thomWeight_def, Finsupp.weight_apply, Finsupp.sum] at hw
        simp only [smul_eq_mul] at hw
        rw [Finset.sum_subset hsup (fun r _ hr ↦ by simp [Finsupp.notMem_support_iff.mp hr])] at hw
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
          at hdeg hw
        have h9 : 2 ^ 3 + 1 = 9 := rfl
        have h31 : μ 3 = 1 := by omega
        have h41 : μ 4 = 1 := by omega
        have h50 : μ 5 = 0 := by omega
        have h60 : μ 6 = 0 := by omega
        have h70 : μ 7 = 0 := by omega
        ext r; by_cases hr : r ∈ ({3, 4, 5, 6, 7} : Finset ℕ)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [h31, h41, h50, h60, h70]
        · have hr0 : μ r = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hr (hsup h)
          have hr34 : r ≠ 3 ∧ r ≠ 4 := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr; exact ⟨hr.1, hr.2.1⟩
          simp [hr0, hr34.1.symm, hr34.2.symm]
    conv_lhs => rw [mv_as_sum_monomial_one (bspinDecompPoly 3), map_sum]
    change (MvPolynomial.lcoeff (ZMod 2) μ₀) _ = 0
    rw [map_sum, map_sum, map_sum, map_sum]; refine Finset.sum_eq_zero fun μ hμ ↦ ?_
    rcases hw123 μ hμ with h123 | rfl
    · have hmem : symmToMv.symm (MvPolynomial.monomial μ 1) ∈ bspinRelIdeal := by
        rcases h123 with h0 | h1 | h2
        · rw [symm_monomial_eq_symmW_mul h0]
          exact Ideal.mul_mem_right _ _ symmW_one_mem_bspinRelIdeal
        · rw [symm_monomial_eq_symmW_mul h1]
          exact Ideal.mul_mem_right _ _ symmW_two_mem_bspinRelIdeal
        · rw [symm_monomial_eq_symmW_mul h2]
          exact Ideal.mul_mem_right _ _ (Ideal.Quotient.eq_zero_iff_mem.mp bspin_w3_eq_zero)
      rw [MvPolynomial.lcoeff_apply,
        Ideal.Quotient.eq_zero_iff_mem.mpr (symmSteenrodSq_mem_bspinRelIdeal 8 hmem), map_zero]; rfl
    · have hvars_lt : ∀ ν ∈ (symmToMv (symmSteenrodSq 8 (symmToMv.symm (MvPolynomial.monomial
          (Finsupp.single 3 1 + Finsupp.single 4 1) 1)))).support, ∀ r, ν r ≠ 0 → r + 1 < 10 := by
        refine vars_lt_two_mul_of_symmSteenrodSq (b := 5) 8 fun ν hν r hr ↦ ?_
        rw [AlgEquiv.apply_symm_apply, MvPolynomial.support_monomial,
          ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero, Finset.mem_singleton] at hν
        subst hν
        rw [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Finsupp.single_apply] at hr
        split_ifs at hr <;> omega
      have hvars_bspin : ∀ ρ ∈ (bspinAlgEquiv (Ideal.Quotient.mk bspinRelIdeal
          (symmSteenrodSq 8 (symmToMv.symm (MvPolynomial.monomial
            (Finsupp.single 3 1 + Finsupp.single 4 1) 1))))).support,
          ∀ j : BSpinIndex, ρ j ≠ 0 → j.1 ≤ 9 := by
        change ∀ ρ ∈ (MvPolynomial.aeval bspinCoeffMap _).support, _
        refine aeval_vars_pred (P := fun j : BSpinIndex ↦ j.1 ≤ 9) (Q := fun r ↦ r + 1 ≤ 9)
          (fun r hr ρ hρ j hj ↦ le_trans (bspinCoeffMap_vars_le r ρ hρ j hj) hr) _
          (fun ν hν r hr ↦ Nat.lt_succ_iff.mp (hvars_lt ν hν r hr))
      rw [MvPolynomial.lcoeff_apply, ← MvPolynomial.notMem_support_iff]; intro hmem
      have h9 := hvars_bspin μ₀ hmem x13 (by simp [μ₀, x4, x13])
      have h13 : x13.1 = 13 := rfl
      omega
  have hg4 : bspinGen 4 = symmW 17 + (∑ t ∈ Finset.range 8, symmW (8 - t) * symmW (9 + t)) +
      symmSteenrodSq 8 (symmToMv.symm (bspinDecompPoly 3)) := by
    have hg3 : bspinGen 3 = symmW 9 + symmToMv.symm (bspinDecompPoly 3) := by
      apply symmToMv.injective; rw [map_add, symmToMv_bspinGen, show (2 ^ 3 : ℕ) = 8 from rfl,
        symmToMv_symmW_succ, AlgEquiv.apply_symm_apply]
    rw [bspinGen_succ, show (2 : ℕ) ^ 3 = 8 from rfl, hg3, map_add]
    have h8 : symmSteenrodSq 8 (symmW 9) =
        symmW 17 + ∑ t ∈ Finset.range 8, symmW (8 - t) * symmW (9 + t) := by
      simpa using symmSteenrodSq_two_pow_w_two_pow_add_one 3
    rw [h8]
  have h0 : bspinAlgEquiv (Ideal.Quotient.mk bspinRelIdeal (bspinGen 4)) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (bspinGen_mem_bspinRelIdeal 4), map_zero]
  have h17_coeff : (bspinAlgEquiv (Ideal.Quotient.mk bspinRelIdeal (symmW 17))).coeff μ₀ = 1 := by
    have hcoeff_all := congrArg (MvPolynomial.lcoeff (ZMod 2) μ₀) h0
    rw [hg4] at hcoeff_all
    simp only [map_add, map_sum, MvPolynomial.lcoeff_apply, AddMonoidAlgebra.coeff_zero]
      at hcoeff_all
    rw [Finset.sum_congr rfl hcoeff_sum_t, hrem_coeff, add_zero, Finset.sum_ite_eq'] at hcoeff_all
    simp only [Finset.mem_range, Nat.reduceLT, ↓reduceIte] at hcoeff_all
    exact zmod2_eq_of_add_eq_zero hcoeff_all
  intro hmk; rw [hmk, map_zero, AddMonoidAlgebra.coeff_zero] at h17_coeff
  exact zero_ne_one h17_coeff

/-! ### Part 5: Thom-Order Compatibility and `normLift` -/

/-- Canonical variable-shifting map `MvPolynomial BSpinIndex (ZMod 2) →ₐ[ZMod 2]
MvPolynomial ℕ (ZMod 2)` sending $w_i \mapsto X_{i-1}$. -/
def normLift : MvPolynomial BSpinIndex (ZMod 2) →ₐ[ZMod 2] MvPolynomial ℕ (ZMod 2) :=
  MvPolynomial.rename fun i : BSpinIndex ↦ i.1 - 1

/-- Definitional unfolding of `normLift`. -/
lemma normLift_def :
    normLift = MvPolynomial.rename (R := ZMod 2) (fun i : BSpinIndex ↦ i.1 - 1) := by
  rw [normLift]

/-- `normLift` sends `MvPolynomial.X i` to `MvPolynomial.X (i.1 - 1)`. -/
@[simp, grind =] theorem normLift_X (i : BSpinIndex) :
    normLift (MvPolynomial.X i) = MvPolynomial.X (i.1 - 1) := by
  rw [normLift_def, MvPolynomial.rename_X]

private lemma normLift_bspinAlgEquiv_mk (f : TauCeti.SymmetricFunction (ZMod 2)) :
    normLift (bspinAlgEquiv (Ideal.Quotient.mk bspinRelIdeal f)) =
      MvPolynomial.aeval (fun r ↦ normLift (bspinCoeffMap r)) (symmToMv f) := by
  change normLift (bspinToMvHom (Ideal.Quotient.mk bspinRelIdeal f)) = _
  rw [bspinToMvHom_mk, symmToBSpinMv, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  exact algHom_aeval_mv normLift bspinCoeffMap (symmToMv f)

private lemma normLift_bspinCoeffMap_props (r : ℕ) :
    (∀ ρ ∈ (normLift (bspinCoeffMap r)).support, thomWeight ρ = r + 1) ∧
    (∀ ρ ∈ (normLift (bspinCoeffMap r)).support, ∀ v, ρ v ≠ 0 → v ≤ r) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    · by_cases hpow : r = 2 ^ Nat.log 2 r
      · set n := Nat.log 2 r; have hrn : r = 2 ^ n := hpow
        have hcomp : normLift (bspinCoeffMap r) =
            MvPolynomial.aeval (fun s ↦ normLift (bspinCoeffMap s)) (bspinDecompPoly n) := by
          rw [hrn, bspinCoeffMap_two_pow, algHom_aeval_mv]
        refine ⟨fun ρ hρ ↦ ?_, fun ρ hρ v hv ↦ ?_⟩
        · rw [hcomp] at hρ; conv_lhs at hρ => rw [mv_as_sum_monomial_one (bspinDecompPoly n)]
          rw [map_sum] at hρ
          obtain ⟨ν, hν, hρν⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hρ)
          rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod] at hρν
          have hprod_w : ∀ S : Finset ℕ, (∀ s ∈ S, s < 2 ^ n) →
              ∀ μ ∈ (∏ s ∈ S, normLift (bspinCoeffMap s) ^ ν s).support,
                thomWeight μ = ∑ s ∈ S, ν s * (s + 1) := by
            classical
            intro S; induction S using Finset.induction with
            | empty =>
              intro _ μ hμ; rw [Finset.prod_empty, MvPolynomial.support_one,
                Finset.mem_singleton] at hμ; subst hμ; simp
            | insert s S hs ihS =>
              intro hS μ hμ; rw [Finset.prod_insert hs] at hμ
              obtain ⟨μ₁, hμ₁, μ₂, hμ₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hμ)
              have hs_lt : s < 2 ^ n := hS s (Finset.mem_insert_self s S)
              have hpow_w : ∀ k : ℕ, ∀ α ∈ (normLift (bspinCoeffMap s) ^ k).support,
                  thomWeight α = k * (s + 1) := fun k ↦ by
                induction k with
                | zero =>
                  intro α hα; rw [pow_zero, MvPolynomial.support_one, Finset.mem_singleton] at hα
                  subst hα; simp
                | succ k ihk =>
                  intro α hα; rw [pow_succ] at hα
                  obtain ⟨α₁, hα₁, α₂, hα₂, rfl⟩ :=
                    Finset.mem_add.mp (MvPolynomial.support_mul _ _ hα)
                  rw [thomWeight_add, ihk α₁ hα₁, (ih s (hrn ▸ hs_lt)).1 α₂ hα₂]; ring
              rw [thomWeight_add, hpow_w (ν s) μ₁ hμ₁,
                ihS (fun t ht ↦ hS t (Finset.mem_insert_of_mem ht)) μ₂ hμ₂, Finset.sum_insert hs]
          have hw := hprod_w ν.support (fun s hs ↦ vars_lt_bspinDecompPoly n ν hν s
            (Finsupp.mem_support_iff.mp hs)) ρ hρν
          have htw := thomWeight_of_mem_bspinDecompPoly n hν
          rw [thomWeight_def, Finsupp.weight_apply, Finsupp.sum] at htw
          simpa only [smul_eq_mul, hrn] using hw.trans htw
        · rw [hcomp] at hρ
          exact aeval_vars_pred (P := fun w ↦ w ≤ r) (Q := fun s ↦ s < r)
            (fun s hs μ hμ w hw ↦ le_trans ((ih s hs).2 μ hμ w hw) (by omega))
            (bspinDecompPoly n) (fun ν hν s hs ↦ hrn ▸ vars_lt_bspinDecompPoly n ν hν s hs)
            ρ hρ v hv
      · have hX : normLift (bspinCoeffMap r) = MvPolynomial.X r := by
          rw [bspinCoeffMap_eq_X hr0 hpow, normLift_X, Nat.add_sub_cancel]
        refine ⟨fun ρ hρ ↦ ?_, fun ρ hρ v hv ↦ ?_⟩ <;>
          rw [hX, MvPolynomial.support_X, Finset.mem_singleton] at hρ <;> subst hρ
        · rw [thomWeight_single, one_mul]
        · rw [Finsupp.single_apply] at hv; split_ifs at hv with hvr <;> [omega; exact absurd rfl hv]

private lemma thomMonoLT_normLift_bspinCoeffMap (r : ℕ) :
    ∀ ρ ∈ (normLift (bspinCoeffMap r)).support,
      ρ = Finsupp.single r 1 ∨ thomMonoLT ρ (Finsupp.single r 1) := by
  intro ρ hρ; rcases eq_or_ne r 0 with rfl | hr0
  · simp at hρ
  · by_cases hpow : r = 2 ^ Nat.log 2 r
    · right; set n := Nat.log 2 r; have hrn : r = 2 ^ n := hpow
      have hcomp : normLift (bspinCoeffMap r) =
          MvPolynomial.aeval (fun s ↦ normLift (bspinCoeffMap s)) (bspinDecompPoly n) := by
        rw [hrn, bspinCoeffMap_two_pow, algHom_aeval_mv]
      have hlt_var : ∀ v, ρ v ≠ 0 → v < r := fun v hv ↦ by
        rw [hcomp] at hρ
        exact aeval_vars_pred (P := fun w ↦ w < r) (Q := fun s ↦ s < r)
          (fun s hs μ hμ w hw ↦ lt_of_le_of_lt ((normLift_bspinCoeffMap_props s).2 μ hμ w hw) hs)
          (bspinDecompPoly n) (fun ν hν s hs ↦ hrn ▸ vars_lt_bspinDecompPoly n ν hν s hs) ρ hρ v hv
      refine thomMonoLT_of_weight_eq_of_vars_lt ?_ hlt_var ⟨r, le_rfl, by simp⟩
      rw [(normLift_bspinCoeffMap_props r).1 ρ hρ, thomWeight_single, one_mul]
    · left
      rw [bspinCoeffMap_eq_X hr0 hpow, normLift_X, MvPolynomial.support_X, Finset.mem_singleton]
        at hρ
      rw [hρ, Nat.add_sub_cancel]

private lemma thomMonoLE_mul {A B : MvPolynomial ℕ (ZMod 2)} {μ₁ μ₂ : ℕ →₀ ℕ}
    (hA : ∀ ρ ∈ A.support, ρ = μ₁ ∨ thomMonoLT ρ μ₁)
    (hB : ∀ ρ ∈ B.support, ρ = μ₂ ∨ thomMonoLT ρ μ₂) :
    ∀ ρ ∈ (A * B).support, ρ = μ₁ + μ₂ ∨ thomMonoLT ρ (μ₁ + μ₂) := by
  classical
  intro ρ hρ; obtain ⟨ρ₁, hρ₁, ρ₂, hρ₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hρ)
  rcases hA ρ₁ hρ₁ with rfl | hlt₁ <;> rcases hB ρ₂ hρ₂ with rfl | hlt₂
  · exact Or.inl rfl
  · exact Or.inr (thomMonoLT_add_left _ hlt₂)
  · exact Or.inr (thomMonoLT_add_right hlt₁ _)
  · exact Or.inr (thomMonoLT_add hlt₁ hlt₂)

private lemma thomMonoLT_bspinNorm_aux (f : TauCeti.SymmetricFunction (ZMod 2)) :
    ∀ ρ ∈ (normLift (bspinAlgEquiv (Ideal.Quotient.mk bspinRelIdeal f))).support,
      ∃ ν ∈ (symmToMv f).support, ρ = ν ∨ thomMonoLT ρ ν := by
  classical
  have hmon : ∀ ν : ℕ →₀ ℕ,
      ∀ ρ ∈ (MvPolynomial.aeval (fun r ↦ normLift (bspinCoeffMap r))
        (MvPolynomial.monomial ν (1 : ZMod 2))).support, ρ = ν ∨ thomMonoLT ρ ν := by
    intro ν; induction ν using Finsupp.induction with
    | zero =>
      intro ρ hρ; rw [MvPolynomial.monomial_zero', map_one, map_one, MvPolynomial.support_one,
        Finset.mem_singleton] at hρ; exact Or.inl hρ
    | single_add r k ν' _ _ ih =>
      have hsplit : MvPolynomial.monomial (Finsupp.single r k + ν') (1 : ZMod 2) =
          MvPolynomial.X r ^ k * MvPolynomial.monomial ν' (1 : ZMod 2) := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      have hpow : ∀ m : ℕ, ∀ ρ ∈ (normLift (bspinCoeffMap r) ^ m).support,
          ρ = Finsupp.single r m ∨ thomMonoLT ρ (Finsupp.single r m) := fun m ↦ by
        induction m with
        | zero =>
          intro ρ hρ; rw [pow_zero, MvPolynomial.support_one, Finset.mem_singleton] at hρ
          subst hρ; exact Or.inl (Finsupp.single_zero r).symm
        | succ m ihm =>
          intro ρ hρ; rw [pow_succ] at hρ
          rw [show Finsupp.single r (m + 1) = Finsupp.single r m + Finsupp.single r 1 by
            rw [← Finsupp.single_add]]
          exact thomMonoLE_mul ihm (thomMonoLT_normLift_bspinCoeffMap r) ρ hρ
      rw [hsplit, map_mul, map_pow, MvPolynomial.aeval_X]; exact thomMonoLE_mul (hpow k) ih
  rw [normLift_bspinAlgEquiv_mk]
  have hf_eq := mv_as_sum_monomial_one (symmToMv f)
  conv in MvPolynomial.aeval _ (symmToMv f) => rw [hf_eq]
  rw [map_sum]; intro ρ hρ
  obtain ⟨ν, hν, hρν⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hρ)
  exact ⟨ν, hν, hmon ν ρ hρν⟩

/-- Thom-order compatibility for `normLift (bspinAlgEquiv (mk f))`: if every monomial of
`symmToMv f` is `≤ μ` in `thomMonoLT`, then every monomial of `normLift (bspinAlgEquiv (mk f))` is
`≤ μ` in `thomMonoLT`. -/
theorem thomMonoLT_bspinNorm (f : TauCeti.SymmetricFunction (ZMod 2)) {μ : ℕ →₀ ℕ}
    (hf : ∀ ν ∈ (symmToMv f).support, ν = μ ∨ thomMonoLT ν μ) :
    ∀ ρ ∈ (normLift (bspinAlgEquiv (Ideal.Quotient.mk bspinRelIdeal f))).support,
      ρ = μ ∨ thomMonoLT ρ μ := by
  intro ρ hρ; obtain ⟨ν, hν, hρν⟩ := thomMonoLT_bspinNorm_aux f ρ hρ
  rcases hρν with rfl | hlt₁
  · exact hf ρ hν
  · rcases hf ν hν with rfl | hlt₂
    · exact Or.inr hlt₁
    · exact Or.inr (thomMonoLT_trans hlt₁ hlt₂)

/-- Strict Thom-order compatibility: if every monomial of `symmToMv f` is strictly `< μ` in
`thomMonoLT`, then every monomial of `normLift (bspinAlgEquiv (mk f))` is strictly `< μ`. -/
theorem thomMonoLT_bspinNorm_lt (f : TauCeti.SymmetricFunction (ZMod 2)) {μ : ℕ →₀ ℕ}
    (hf : ∀ ν ∈ (symmToMv f).support, thomMonoLT ν μ) :
    ∀ ρ ∈ (normLift (bspinAlgEquiv (Ideal.Quotient.mk bspinRelIdeal f))).support,
      thomMonoLT ρ μ := by
  intro ρ hρ; obtain ⟨ν, hν, hρν⟩ := thomMonoLT_bspinNorm_aux f ρ hρ
  rcases hρν with rfl | hlt₁ <;> [exact hf ρ hν; exact thomMonoLT_trans hlt₁ (hf ν hν)]

/-- On any `boBasisPred` multi-index `I`, `normLift (bspinAlgEquiv (mk (symmWWord I.1)))`
recovers `symmToMv (symmWWord I.1)` verbatim. -/
theorem normLift_bspinAlgEquiv_symmWWord_of_boBasisPred {I : AdmissibleSqIndex}
    (hI : boBasisPred I) :
    normLift (bspinAlgEquiv (Ideal.Quotient.mk bspinRelIdeal (symmWWord I.1))) =
      symmToMv (symmWWord I.1) := by
  have hmem : ∀ i ∈ I.1, 4 ≤ i ∧ ¬ isPowTwoAddOne i := by
    rw [boBasisPred_iff] at hI; intro i hi
    rcases hlst : I.1.getLast? with _ | l
    · exact absurd hi (by simp [List.getLast?_eq_none_iff.mp hlst])
    · exact ⟨le_trans (hI.2 l hlst) (le_of_mem_of_getLast?_admissible I.2 hi hlst), hI.1 i hi⟩
  have hwalk : ∀ L : List ℕ, (∀ i ∈ L, 4 ≤ i ∧ ¬ isPowTwoAddOne i) →
      normLift (bspinAlgEquiv (Ideal.Quotient.mk bspinRelIdeal (symmWWord L))) =
        symmToMv (symmWWord L) := fun L hL ↦ by
    induction L with
    | nil => simp
    | cons a L' ih =>
      have ha := hL a List.mem_cons_self
      rw [symmWWord_cons, map_mul, map_mul, map_mul, bspinAlgEquiv_mk_symmW_of_bspinIndex ha,
        normLift_X, ih (fun i hi ↦ hL i (List.mem_cons_of_mem a hi)),
        map_mul, symmToMv_symmW_of_pos (by omega : 0 < a)]
  exact hwalk I.1 hmem

private def bspinThomToMvFun : bspinThom → MvPolynomial BSpinIndex (ZMod 2) :=
  Quotient.lift (fun u : SymmetricThom ↦
      bspinAlgEquiv (Ideal.Quotient.mk bspinRelIdeal u.toSymm)) fun u v huv ↦ by
    have hsub : u - v ∈ bspinThomSubmodule := (Submodule.quotientRel_def _).mp huv
    rw [bspinThomSubmodule_def, mem_thomIdealSubmodule_iff] at hsub
    have hadd : u.toSymm = (u - v).toSymm + v.toSymm := by rw [← toSymm_add, sub_add_cancel]
    rw [hadd, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hsub, zero_add]

private lemma bspinThomToMvFun_mk (u : SymmetricThom) :
    bspinThomToMvFun (bspinThomMk u) =
      bspinAlgEquiv (Ideal.Quotient.mk bspinRelIdeal u.toSymm) := by
  rw [bspinThomMk_def]; rfl

/-- Linear map `bspinThom →ₗ[ZMod 2] MvPolynomial BSpinIndex (ZMod 2)` identifying the Thom
$\mathcal{A}$-module quotient with $H^*(BSpin)$. -/
def bspinThomToMv : bspinThom →ₗ[ZMod 2] MvPolynomial BSpinIndex (ZMod 2) where
  toFun := bspinThomToMvFun
  map_add' x y := by
    obtain ⟨u, rfl⟩ := bspinThomSubmodule.mkQ_surjective x
    obtain ⟨v, rfl⟩ := bspinThomSubmodule.mkQ_surjective y
    change bspinThomToMvFun (bspinThomSubmodule.mkQ u + bspinThomSubmodule.mkQ v) =
      bspinThomToMvFun (bspinThomSubmodule.mkQ u) + bspinThomToMvFun (bspinThomSubmodule.mkQ v)
    rw [← map_add, ← bspinThomMk_def, bspinThomToMvFun_mk, bspinThomToMvFun_mk,
      bspinThomToMvFun_mk, toSymm_add, map_add, map_add]
  map_smul' c x := by
    rw [RingHom.id_apply]
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c with rfl | rfl
    · rw [zero_smul, zero_smul, ← map_zero bspinThomMk, bspinThomToMvFun_mk, toSymm_zero,
        map_zero, map_zero]
    · rw [one_smul, one_smul]

/-- `bspinThomToMv (bspinThomMk u) = bspinAlgEquiv (mk u.toSymm)`. -/
@[simp, grind =] theorem bspinThomToMv_bspinThomMk (u : SymmetricThom) :
    bspinThomToMv (bspinThomMk u) = bspinAlgEquiv (Ideal.Quotient.mk bspinRelIdeal u.toSymm) := by
  rw [bspinThomToMv]; exact bspinThomToMvFun_mk u

end Papers.arxiv_2401_06615
