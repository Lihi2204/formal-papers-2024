module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fumio Hiroshima, Noriaki Teranishi,
   "Conjugate Operators of 1D-harmonic Oscillator", arXiv:2404.12286 (v1),
   https://arxiv.org/abs/2404.12286. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_12286.Defs
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Galapon and Generalized Galapon Operators (Sections 5.1–5.2, `arXiv:2404.12286v1`) -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Topology Finset
open Complex (I I_ne_zero I_sq conj_I norm_I norm_real norm_ofNat mul_conj normSq_eq_norm_sq exp
  exp_zero exp_conj exp_add ofReal_zero ofReal_one ofReal_mul ofReal_sum ofReal_sub ofReal_ne_zero
  ofRealCLM ofRealCLM_apply hasDerivAt_exp real_smul)
open ContinuousLinearMap (adjoint adjoint_id adjoint_comp adjoint_adjoint adjoint_inner_left)
open LinearPMap (unitaryConj mem_unitaryConj_domain_iff unitaryConj_apply pow_domain domainPow_zero
  pow_zero_apply pow_succ_apply mem_domainPow_succ)
open Real (pi_pos pi_ne_zero rpow_neg rpow_two rpow_mul rpow_pos_of_pos summable_nat_rpow_inv)
open Submodule (span span_le subset_span span_induction sum_mem smul_mem neg_mem)
open intervalIntegral (integral_eq_sub_of_hasDerivAt integral_finsetSum integral_mono_on)
open lp (coeFn_add coeFn_smul coeFn_neg)
open scoped ComplexConjugate ENNReal InnerProductSpace
namespace Papers.arxiv_2404_12286
local notation3 "π" => Real.pi
local notation3 "iCM" => intervalIntegral.integral_const_mul
local notation3 "uCA" => unitaryConj_apply
local notation3 "oSE" => opSeries_apply_eq
local notation3 "lExt" => LinearPMap.ext
local notation3 "lSq" => ell2_summable_norm_sq
local notation3 "sNA" => summable_nat_add_iff
local notation3 "mLD" => mem_lpDiagonalOpDomain_iff_summable
local notation3 "lP" => leftShift.toLinearMap.toPMap ⊤
local notation3 "rP" => rightShift.toLinearMap.toPMap ⊤
local notation3:max "pm(" T ")" => (T : ell2 →L[ℂ] ell2).toLinearMap.toPMap ⊤
local notation3:max "log1(" A ")" => opLog (oneSubOp A)
local notation3:max "Cm(" A ")" => opComm numberOp A
local notation3:max "pG(" g "," n ")" => ∏ k ∈ range n, (g : ℕ → ℂ) k
local notation3:max "c1(" k ")" => (((k + 1 : ℕ) : ℂ)⁻¹)
local notation3:max "r1(" k ")" => (((k + 1 : ℕ) : ℝ)⁻¹)
private abbrev uCD {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] {U : H₁ ≃ₗᵢ[ℂ] H₂} {A} {y} :=
  @mem_unitaryConj_domain_iff ℂ _ H₁ _ _ H₂ _ _ U A y
private theorem peq {A B : ell2 →ₗ.[ℂ] ell2} (h : A = B) {x} (hx : x ∈ A.domain)
    (hx' : x ∈ B.domain) : A ⟨x, hx⟩ = B ⟨x, hx'⟩ := by subst h; rfl
private abbrev mOC {A : ell2 →ₗ.[ℂ] ell2} {φ} := @mem_opComm_domain_iff ell2 _ _ numberOp A φ
private abbrev mOS {T : ℕ → ell2 →ₗ.[ℂ] ell2} {φ} := @mem_opSeriesDomain_iff ell2 _ _ T φ
private theorem pNe {g : ℕ → ℂ} (hg : ∀ j, g j ≠ 0) (n) : pG(g,n) ≠ 0 :=
  prod_ne_zero_iff.mpr fun j _ ↦ hg j
private theorem smulAt (c : ℂ) (φ : ell2) (n : ℕ) : (c • φ) n = c * φ n := rfl
private theorem nsub {a b : ℕ} (h : b ≤ a) : ((a - b : ℕ) : ℂ) = (a : ℂ) - b := by
  linear_combination (by exact_mod_cast Nat.sub_add_cancel h : ((a - b : ℕ) : ℂ) + b = a)
private theorem lpSum {ι : Type*} (s : Finset ι) (f : ι → ell2) (k : ℕ) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := map_sum (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 k) f s
private theorem sqInv : Summable fun k : ℕ ↦ r1(k) ^ 2 := by
  simpa [inv_pow] using (sNA 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
private theorem notSum1 : ¬ Summable fun _ : ℕ ↦ (1 : ℝ) := fun hs ↦
  one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero)
private theorem neBot {S : Submodule ℂ ell2} (h : Dense (S : Set ell2)) : S ≠ ⊥ := fun h' ↦ by
  rw [h', Submodule.bot_coe, dense_iff_closure_eq, closure_singleton] at h
  have h0 := congrArg (fun f : ell2 ↦ f 0) (Set.mem_singleton_iff.mp (h ▸ Set.mem_univ (xi 0)))
  simp [xi_apply] at h0
private theorem sumProd {f : ℕ → ℂ} {g : ℕ → ℝ} (hf : Summable fun n ↦ ‖f n‖ ^ 2)
    (hg : Summable fun n ↦ g n ^ 2) : Summable fun n ↦ ‖f n‖ * |g n| :=
  ((hf.add hg).div_const 2).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ by
    nlinarith [sq_nonneg (‖f n‖ - |g n|), sq_abs (g n)]
theorem opLog_oneSubOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A : H →ₗ.[ℂ] H) :
    opLog (oneSubOp A) = opSeries (fun k ↦ (-c1(k)) • A.pow (k + 1)) :=
  congrArg (fun B : H →ₗ.[ℂ] H ↦ opSeries fun k ↦ (-c1(k)) • B.pow (k + 1))
    (lExt (by rw [oneSubOp_domain, oneSubOp_domain]) fun x _ _ ↦ sub_sub_cancel x _)
theorem dense_ell2Fin : Dense (ell2Fin : Set ell2) := fun φ ↦
  mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top φ) (.of_forall fun _ ↦
    sum_mem _ fun n _ ↦ (show lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (φ n) = φ n • xi n by
      ext k; simp [lp.single_apply, Pi.single_apply, smulAt, xi_apply]) ▸
      smul_mem _ _ (subset_span ⟨n, rfl⟩))
private theorem finDiag (f : ℕ → ℂ) {φ : ell2} (N : ℕ) (hN : ∀ n ≥ N, φ n = 0) :
    φ ∈ (diagOp f).domain := (mLD _ _).mpr <|
  summable_of_ne_finset_zero (s := range N) fun n hn ↦ by simp [hN n (by simpa using hn)]
private theorem serEv {T : ℕ → ell2 →ₗ.[ℂ] ell2} {φ} (hφ : φ ∈ (opSeries T).domain)
    (hd : ∀ k, φ ∈ (T k).domain) (n : ℕ) :
    Tendsto (fun K ↦ ∑ k ∈ range K, T k ⟨φ, hd k⟩ n) atTop (𝓝 (opSeries T ⟨φ, hφ⟩ n)) :=
  let ⟨hd', L, hL⟩ := mOS.mp hφ
  oSE hd' hL ▸ (((lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n).continuous.tendsto L).comp hL).congr fun _ ↦
    lpSum ..
private theorem serAdj {T S : ℕ → ell2 →ₗ.[ℂ] ell2} (h : ∀ k, (T k).IsFormalAdjoint (S k)) :
    (opSeries T).IsFormalAdjoint (opSeries S) := fun u v ↦ by
  obtain ⟨hu, Lu, hLu⟩ := mOS.mp u.2; obtain ⟨hv, Lv, hLv⟩ := mOS.mp v.2
  rw [oSE hu hLu, oSE hv hLv]
  exact tendsto_nhds_unique (((continuous_inner (𝕜 := ℂ) (E := ell2)).tendsto (Lu, v.1)).comp
    (hLu.prodMk_nhds tendsto_const_nhds)) ((((innerSL ℂ u.1).continuous.tendsto Lv).comp hLv).congr
      fun _ ↦ by simpa [sum_inner, inner_sum] using
        sum_congr rfl fun k _ ↦ (h k ⟨u.1, hu k⟩ ⟨v.1, hv k⟩).symm)
private theorem shiftSplit {n K : ℕ} (hK : n ≤ K) (f : ℕ → ℂ) :
    (∑ k ∈ range K, ((if k + 1 ≤ n then f (n - (k + 1)) else 0) + f (n + (k + 1)))) =
      (∑ m ∈ range (n + K + 1), f m) - f n := by
  rw [sum_add_distrib, ← sum_subset (range_mono hK) fun k _ hk ↦ by
      simp [show ¬ k + 1 ≤ n by have := mem_range.not.mp hk; omega],
    show n + K + 1 = (n + 1) + K by omega, sum_range_add, sum_range_succ, add_right_comm,
    add_sub_cancel_right]
  exact congrArg₂ (· + ·) ((sum_range_reflect f n).symm ▸ sum_congr rfl fun k hk ↦ by
    have := mem_range.mp hk; simp [show k + 1 ≤ n by omega, show n - (k + 1) = n - 1 - k by omega])
    (sum_congr rfl fun _ _ ↦ congrArg f (by omega))
private theorem sumDiv (φ : ell2) (n : ℕ) :
    Summable fun m : ℕ ↦ if m = n then (0 : ℂ) else φ m / ((n : ℂ) - m) :=
  Summable.of_norm <| (sumProd (g := fun m ↦ if m = n then 0 else ‖(n : ℂ) - m‖⁻¹) (lSq φ) <|
    (sNA (n + 1)).mp <| sqInv.congr fun k ↦ by
      simp only [show k + (n + 1) ≠ n by omega, ↓reduceIte, norm_neg, Complex.norm_natCast,
        show (n : ℂ) - ((k + (n + 1) : ℕ) : ℂ) = -(((k + 1 : ℕ) : ℂ)) by push_cast; ring]).congr
    fun m ↦ by by_cases h : m = n <;> simp [h, div_eq_mul_inv]
/-- Weighted left shift `g_N L` on `ℓ²(ℕ)`. -/
def gShiftLeft (g : ℕ → ℂ) : ell2 →ₗ.[ℂ] ell2 := opComp (diagOp g) lP
theorem gShiftLeft_def (g : ℕ → ℂ) : gShiftLeft g = opComp (diagOp g) lP := rfl
/-- Weighted right shift `L* g_N⁻¹` on `ℓ²(ℕ)`. -/
def gShiftRight (g : ℕ → ℂ) : ell2 →ₗ.[ℂ] ell2 := opComp rP (diagOp fun n ↦ (g n)⁻¹)
theorem gShiftRight_def (g : ℕ → ℂ) : gShiftRight g = opComp rP (diagOp fun n ↦ (g n)⁻¹) := rfl
/-- Generalized Galapon operator `L_g = i (log(I - g_N L) - log(I - L* g_N⁻¹))` on `ℓ²(ℕ)`. -/
def genGalaponOp (g : ℕ → ℂ) : ell2 →ₗ.[ℂ] ell2 := I • (log1(gShiftLeft g) - log1(gShiftRight g))
local notation3:max "gL(" g ")" => gShiftLeft g
local notation3:max "gR(" g ")" => gShiftRight g
local notation3:max "Lg(" g ")" => genGalaponOp g
private theorem pShift {g : ℕ → ℂ} (hg : ∀ j, g j ≠ 0) (a b : ℕ) :
    (∏ j ∈ range b, g (a + j)) = pG(g,a + b) * pG(g,a)⁻¹ := by
  rw [prod_range_add, mul_comm pG(g,a), mul_assoc, mul_inv_cancel₀ (pNe hg a), mul_one]
private theorem diagU {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) (φ : ell2) : φ ∈ (diagOp f).domain :=
  (mLD _ _).mpr <| (lSq φ).congr fun n ↦ by rw [hf n, one_pow, one_mul]
private theorem gSL1 : gL(fun _ ↦ 1) = lP := lExt (by ext _; exact
  ⟨fun _ ↦ trivial, fun _ ↦ mem_opCompDomain_iff.mpr ⟨trivial, diagU (fun _ ↦ norm_one) _⟩⟩)
  fun φ _ _ ↦ by ext n; change (1 : ℂ) * leftShift φ n = leftShift φ n; rw [one_mul]
private theorem gSR1 : gR(fun _ ↦ 1) = rP := lExt (by ext _; exact
  ⟨fun _ ↦ trivial, fun _ ↦ mem_opCompDomain_iff.mpr ⟨diagU (fun _ ↦ by simp) _, trivial⟩⟩)
  fun φ _ _ ↦ by ext n; cases n with | zero => rfl | succ m => change (1 : ℂ)⁻¹ * φ m = φ m; simp
private theorem gSLp (g : ℕ → ℂ) : ∀ (k : ℕ) (φ : (gL(g).pow k).domain) (n : ℕ),
    gL(g).pow k φ n = (∏ j ∈ range k, g (n + j)) * (φ : ell2) (n + k)
  | 0, _, _ => by rw [pow_zero_apply]; simp
  | k + 1, φ, n => by
    rw [pow_succ_apply, gSLp g k _ n]; change (∏ j ∈ range k, g (n + j)) * (g (n + k) * φ.1 _) = _
    rw [← mul_assoc, ← prod_range_succ (fun j ↦ g (n + j)) k]; rfl
private theorem gSRp (g : ℕ → ℂ) : ∀ (k : ℕ) (φ : (gR(g).pow k).domain) (n : ℕ), gR(g).pow k φ n =
    if k ≤ n then (∏ j ∈ range k, g (n - k + j))⁻¹ * (φ : ell2) (n - k) else 0
  | 0, _, _ => by rw [pow_zero_apply]; simp
  | k + 1, φ, n => by
    rw [pow_succ_apply, gSRp g k _ n]; by_cases hk : k + 1 ≤ n
    · simp only [hk, show k ≤ n by omega, ↓reduceIte, show n - k = (n - (k + 1)) + 1 by omega]
      change (∏ j ∈ range k, g (n - (k + 1) + 1 + j))⁻¹ * ((g (n - (k + 1)))⁻¹ * φ.1 _) = _
      rw [← mul_assoc, ← mul_inv, prod_range_succ' (fun j ↦ g (n - (k + 1) + j)) k, add_zero]
      congr 3; exact prod_congr rfl fun _ _ ↦ congrArg g (by ac_rfl)
    · by_cases hk' : k ≤ n
      · simp only [hk, hk', ↓reduceIte, show n - k = 0 by omega]; change _ * (0 : ℂ) = 0; simp
      · simp [hk, hk']
private theorem finPow (g : ℕ → ℂ) : ∀ (k : ℕ) {φ : ell2} {N}, (∀ n ≥ N, φ n = 0) →
    φ ∈ (gL(g).pow k).domain ∧ φ ∈ (gR(g).pow k).domain
  | 0, _, _, _ => by simp
  | k + 1, φ, N, hN => by
    simp only [pow_domain, mem_domainPow_succ]
    exact ⟨⟨mem_opCompDomain_iff.mpr ⟨trivial, finDiag g N fun n hn ↦ hN (n + 1) (by omega)⟩,
        (finPow g k (N := N) fun n hn ↦ by
          change g n * φ (n + 1) = 0; rw [hN _ (by omega), mul_zero]).1⟩,
      ⟨mem_opCompDomain_iff.mpr ⟨finDiag _ N hN, trivial⟩, (finPow g k (N := N + 1) fun n hn ↦ by
        cases n with | zero => omega | succ m => change (g m)⁻¹ * φ m = 0
                                                 rw [hN m (by omega), mul_zero]).2⟩⟩
private theorem xiFin (m n) (h : n ≥ m + 1) : xi m n = 0 := by simp [xi_apply, show n ≠ m by omega]
private theorem logTend (A : ell2 →ₗ.[ℂ] ell2) (x : ell2)
    (hd : ∀ k, x ∈ ((-c1(k)) • A.pow (k + 1)).domain) (L : ell2)
    (ht : Tendsto (fun K ↦ ∑ k ∈ range K, ((-c1(k)) • A.pow (k + 1)) ⟨x, hd k⟩) atTop (𝓝 L)) :
    ∃ hx : x ∈ log1(A).domain, log1(A) ⟨x, hx⟩ = L :=
  ⟨opLog_oneSubOp A ▸ ⟨hd, L, ht⟩, (peq (opLog_oneSubOp A) _ ⟨hd, L, ht⟩).trans (oSE hd ht)⟩
private theorem gSLxi (g : ℕ → ℂ) (m : ℕ) :
    ∃ hm : xi m ∈ log1(gL(g)).domain, log1(gL(g)) ⟨xi m, hm⟩ = -∑ k ∈ range m,
      (c1(k) * ∏ j ∈ range (k + 1), g (m - (k + 1) + j)) • xi (m - (k + 1)) :=
  logTend _ (xi m) (fun k ↦ (finPow g (k + 1) (xiFin m)).1) _ <|
    tendsto_atTop_of_eventually_const (i₀ := m) fun K hK ↦ by
      rw [← sum_subset (range_mono hK) fun k _ hk ↦ by
          have := mem_range.not.mp hk; ext n; change (-c1(k)) * gL(g).pow (k + 1) ⟨xi m, _⟩ n = 0
          rw [gSLp, xi_apply]; simp [show n + (k + 1) ≠ m by omega], ← sum_neg_distrib]
      refine sum_congr rfl fun k hk ↦ ?_; ext n; have := mem_range.mp hk
      simp only [LinearPMap.smul_apply, coeFn_neg, Pi.neg_apply, smulAt, gSLp, xi_apply]
      by_cases hn : n + (k + 1) = m; · obtain rfl : n = m - (k + 1) := (by omega); simp [hn]
      · simp [hn, show n ≠ m - (k + 1) by omega]
private theorem gSRxi {g : ℕ → ℂ} (m : ℕ) (hc : Summable fun k : ℕ ↦
      ‖(-c1(k)) * (∏ j ∈ range (k + 1), g (m + j))⁻¹‖ ^ 2) :
    ∃ hm : xi m ∈ log1(gR(g)).domain, log1(gR(g)) ⟨xi m, hm⟩ = -∑' k : ℕ,
      (c1(k) * (∏ j ∈ range (k + 1), g (m + j))⁻¹) • xi (m + (k + 1)) ∧ ∀ n, m < n →
        log1(gR(g)) ⟨xi m, hm⟩ n = -(((n - m : ℕ) : ℂ)⁻¹) * (∏ j ∈ range (n - m), g (m + j))⁻¹ := by
  let c (k : ℕ) : ℂ := (-c1(k)) * (∏ j ∈ range (k + 1), g (m + j))⁻¹
  let L : ell2 := mkEll2 (fun n ↦ if m < n then c (n - m - 1) else 0) <| (sNA (m + 1)).mp
    (hc.congr fun k ↦ by
      simp [c, show m < k + (m + 1) by omega, show k + (m + 1) - m - 1 = k by omega])
  have hL : HasSum (fun k : ℕ ↦ c k • xi (m + (k + 1))) L :=
    ((Function.Injective.hasSum_iff (g := fun k ↦ m + (k + 1)) (fun _ _ h ↦ by dsimp at h; omega)
      fun n hn ↦ by simp [L, show ¬ m < n from fun h ↦ hn ⟨n - m - 1, by dsimp; omega⟩]).mpr
      (lp.hasSum_single ENNReal.ofNat_ne_top L)).congr_fun fun k ↦ by
        ext n; simp [L, lp.single_apply, Pi.single_apply, smulAt, xi_apply,
          show m < m + (k + 1) by omega]
  obtain ⟨hm, hEq⟩ := logTend _ (xi m) (fun k ↦ (finPow g (k + 1) (xiFin m)).2) L <|
    hL.tendsto_sum_nat.congr fun _ ↦ sum_congr rfl fun k _ ↦ by
      ext n; simp only [LinearPMap.smul_apply, smulAt, gSRp, xi_apply, c]; by_cases h : k + 1 ≤ n
      · by_cases hn : n = m + (k + 1); · subst hn; simp [h]
        · simp [h, hn, show n - (k + 1) ≠ m by omega]
      · simp [h, show n ≠ m + (k + 1) by omega]
  exact ⟨hm, by rw [hEq, ← hL.tsum_eq, ← tsum_neg]; exact tsum_congr fun _ ↦ by simp [c, neg_smul],
    fun n hn ↦ by rw [hEq]; change (if m < n then c (n - m - 1) else 0) = _
                  simp only [hn, ↓reduceIte, c, show n - m - 1 + 1 = n - m by omega]⟩
private theorem commFin0 {g : ℕ → ℂ} (hg : ∀ k, g k ≠ 0) (hmain : ∀ d : ℕ, Summable fun k : ℕ ↦
      ‖pG(g,k + d + 1)⁻¹‖ ^ 2 * r1(k) ^ 2) :
    ell2Fin ≤ Lg(g).domain ∧ ∀ (s : Finset ℕ) (c : ℕ → ℂ), (∑ m ∈ s, c m * pG(g,m)) = 0 →
      (∑ m ∈ s, c m • xi m) ∈ Cm(Lg(g)).domain := by
  have hxiG (m : ℕ) : ∃ hm : xi m ∈ Lg(g).domain, ∀ n, m < n →
      Lg(g) ⟨xi m, hm⟩ n = I * pG(g,n)⁻¹ * (pG(g,m) / ((n - m : ℕ) : ℂ)) := by
    obtain ⟨hmL, hvalL⟩ := gSLxi g m; obtain ⟨hmR, _, hvalR⟩ := gSRxi (g := g) m <|
      ((hmain m).mul_left (‖pG(g,m)‖ ^ 2)).congr fun k ↦ by
        rw [pShift hg m (k + 1), show m + (k + 1) = k + m + 1 by omega]
        simp only [mul_inv, inv_inv, norm_mul, norm_neg, norm_inv, norm_natCast, mul_pow]; ring
    exact ⟨⟨hmL, hmR⟩, fun n hn ↦ by
      change I * (log1(gL(g)) ⟨xi m, hmL⟩ n - log1(gR(g)) ⟨xi m, hmR⟩ n) = _
      rw [hvalL, coeFn_neg, Pi.neg_apply, lpSum, sum_eq_zero fun k _ ↦ by
          simp [smulAt, xi_apply, show n ≠ m - (k + 1) by omega], neg_zero, hvalR n hn,
        pShift hg m (n - m), Nat.add_sub_of_le hn.le, mul_inv, inv_inv]; ring⟩
  have hfin : ell2Fin ≤ Lg(g).domain := span_le.mpr fun _ ⟨m, hm⟩ ↦ hm ▸ (hxiG m).1
  refine ⟨hfin, fun s c hsum0 ↦ ?_⟩
  have hφf := sum_mem ell2Fin fun m (_ : m ∈ s) ↦ smul_mem _ (c m) (subset_span ⟨m, rfl⟩)
  have hNd := sum_mem numberOp.domain fun m (_ : m ∈ s) ↦
    smul_mem _ (c m) (finDiag _ (m + 1) (xiFin m))
  have hNm : numberOp ⟨_, hNd⟩ ∈ ell2Fin := (show numberOp ⟨_, hNd⟩ = ∑ m ∈ s, (↑m * c m) • xi m
    by ext n; simp only [numberOp_def, lpDiagonalOp_apply, lpSum, mul_sum, smulAt, xi_apply]
       exact sum_congr rfl fun m _ ↦ by split_ifs with h <;> simp [h]).symm ▸
    sum_mem _ fun m _ ↦ smul_mem _ _ (subset_span ⟨m, rfl⟩)
  refine mOC.mpr ⟨⟨hfin hφf, ?_⟩, ⟨hNd, hfin hNm⟩⟩
  have hmap : Lg(g) ⟨_, hfin hφf⟩ = ∑ m ∈ s, c m • Lg(g) ⟨xi m, (hxiG m).1⟩ :=
    (congrArg Lg(g).toFun (Subtype.ext (by simp) : (⟨_, hfin hφf⟩ : Lg(g).domain) =
      ∑ m ∈ s, c m • ⟨xi m, (hxiG m).1⟩)).trans <|
      (map_sum Lg(g).toFun _ _).trans (sum_congr rfl fun _ _ ↦ map_smul _ _ _)
  let d := s.sup id; let M : ℝ := ∑ m ∈ s, ‖(m : ℂ) * c m * pG(g,m)‖
  rw [numberOp_def, lpDiagonalOp_domain, mLD, ← sNA (d + 1)]
  refine ((hmain d).mul_left (M ^ 2)).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  let n := k + (d + 1); rw [← mul_pow, ← mul_pow, ← mul_pow, ← norm_mul]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [show (n : ℂ) * Lg(g) ⟨_, hfin hφf⟩ n = I * pG(g,n)⁻¹ * ∑ m ∈ s,
      ((m : ℂ) * c m * pG(g,m)) / ((n - m : ℕ) : ℂ) by
    rw [hmap, lpSum, mul_sum, mul_sum, ← sub_zero (∑ m ∈ s, _),
      ← (show ∑ m ∈ s, I * pG(g,n)⁻¹ * (c m * pG(g,m)) = 0 by rw [← mul_sum, hsum0, mul_zero]),
      ← sum_sub_distrib]; refine sum_congr rfl fun m hm ↦ ?_
    have hmn : m < n := Nat.lt_of_le_of_lt (le_sup (f := id) hm) (by omega)
    rw [smulAt, (hxiG m).2 n hmn, nsub hmn.le]
    field_simp [sub_ne_zero.mpr (Nat.cast_injective.ne hmn.ne'), pNe hg n]; ring,
    show k + d + 1 = n by omega, norm_mul, norm_mul, norm_I, one_mul, mul_left_comm M]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans <| by
    rw [sum_mul]; refine sum_le_sum fun m hm ↦ ?_; rw [norm_div, norm_natCast, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by exact_mod_cast
      (show k + 1 ≤ n - m by have := le_sup (f := id) hm; dsimp at this; omega))) (norm_nonneg _))
    (by positivity)
theorem xi_mem_opLog_oneSub_leftShift (n : ℕ) : xi n ∈ log1(lP).domain :=
  gSL1 ▸ (gSLxi (fun _ ↦ 1) n).1
theorem opLog_oneSub_leftShift_xi (n : ℕ) : log1(lP) ⟨xi n, xi_mem_opLog_oneSub_leftShift n⟩ =
    -∑ k ∈ Icc 1 n, ((k : ℂ)⁻¹) • xi (n - k) := let ⟨hm, hval⟩ := gSLxi (fun _ ↦ 1) n
  by rw [peq (congrArg (fun A ↦ log1(A)) gSL1.symm) _ hm, hval, show Icc 1 n = (range n).image (·+1)
    by ext x; simp only [mem_Icc, mem_image, mem_range]; exact ⟨fun _ ↦ ⟨x-1, by omega⟩, by omega⟩,
    sum_image fun _ _ _ _ _ ↦ by omega]; simp
private theorem sqInv1 : Summable fun k : ℕ ↦ ‖(-c1(k)) * (∏ _ ∈ range (k + 1), (1 : ℂ))⁻¹‖ ^ 2 :=
  sqInv.congr fun _ ↦ by
    rw [prod_const_one, inv_one, mul_one, norm_neg, norm_inv, Complex.norm_natCast]
theorem xi_mem_opLog_oneSub_rightShift (n : ℕ) : xi n ∈ log1(rP).domain :=
  gSR1 ▸ (gSRxi (g := fun _ ↦ 1) n sqInv1).1
theorem opLog_oneSub_rightShift_xi (n : ℕ) : log1(rP) ⟨xi n, xi_mem_opLog_oneSub_rightShift n⟩ =
    -∑' k : ℕ, c1(k) • xi (n + (k + 1)) := let ⟨hm, hval, _⟩ := gSRxi (g := fun _ ↦ 1) n sqInv1
  by rw [peq (congrArg (fun A ↦ log1(A)) gSR1.symm) _ hm, hval]; simp
/-- **Lemma 5.1 (`\label{212}`):** `ℓ²_fin ⊆ D(log(1 - L)) ∩ D(log(1 - L*))`. -/
theorem ell2Fin_le_dom_opLog_shifts : ell2Fin ≤ log1(lP).domain ⊓ log1(rP).domain :=
  span_le.mpr fun _ ⟨n, h⟩ ↦ h ▸ ⟨xi_mem_opLog_oneSub_leftShift n, xi_mem_opLog_oneSub_rightShift n⟩
/-- **Remark 5.2(2):** `log(1 - L)` maps `ℓ²_fin` into `ℓ²_fin`. -/
theorem opLog_oneSub_leftShift_mapsTo_ell2Fin (φ : ell2Fin) :
    log1(lP) ⟨φ.1, (ell2Fin_le_dom_opLog_shifts φ.2).1⟩ ∈ ell2Fin :=
  let hE := ell2Fin_le_dom_opLog_shifts
  span_induction (fun _ ⟨n, hn⟩ ↦ hn ▸ (opLog_oneSub_leftShift_xi n).symm ▸ neg_mem _
    (sum_mem _ fun k _ ↦ smul_mem _ _ (subset_span ⟨n - k, rfl⟩)))
    (log1(lP).map_zero.symm ▸ ell2Fin.zero_mem)
    (fun _ _ hx hy ix iy ↦ log1(lP).map_add ⟨_, (hE hx).1⟩ ⟨_, (hE hy).1⟩ ▸ ell2Fin.add_mem ix iy)
    (fun c _ hx ihx ↦ log1(lP).map_smul c ⟨_, (hE hx).1⟩ ▸ ell2Fin.smul_mem c ihx) φ.2
private theorem pmPow (T : ell2 →L[ℂ] ell2) : ∀ k : ℕ, pm(T).pow k = pm(T ^ k)
  | 0 => lExt (by rw [pow_domain, domainPow_zero]; rfl) fun _ _ _ ↦ pow_zero_apply _ _
  | k + 1 => have ih := pmPow T k
    have hdk : pm(T).domainPow k = ⊤ := by simpa [pow_domain] using congrArg LinearPMap.domain ih
    lExt (by ext x; rw [pow_domain, @mem_domainPow_succ ℂ ell2 _ _ _ pm(T) k x, hdk]; simp)
      fun x hx _ ↦ by
        rw [pow_succ_apply]
        simpa [pow_succ, mul_apply_eq_comp] using peq ih (LinearPMap.apply_mem_domainPow hx) trivial
/-- **Definition 5.3:** The Galapon operator `L_G` on `ℓ²(ℕ)`. -/
def galaponOp : ell2 →ₗ.[ℂ] ell2 :=
  opSeries fun k ↦ (I / ((k + 1 : ℕ) : ℂ)) • pm(rightShift ^ (k + 1) - leftShift ^ (k + 1))
theorem opLog_diff_le_galaponOp : I • (log1(lP) - log1(rP)) ≤ galaponOp := by
  have eP (T : ell2 →L[ℂ] ell2) : log1(pm(T)) = opSeries fun k ↦ (-c1(k)) • pm(T ^ (k + 1)) := by
    rw [opLog_oneSubOp]; exact congrArg opSeries (funext fun k ↦ congrArg _ (pmPow _ _))
  have hc (φ : ell2) (hL : φ ∈ log1(lP).domain) (hR : φ ∈ log1(rP).domain) : Tendsto (fun K ↦
      ∑ k ∈ range K, ((I / ((k + 1 : ℕ) : ℂ)) • pm(rightShift ^ (k + 1) - leftShift ^ (k + 1)))
        ⟨φ, trivial⟩) atTop (𝓝 (I • (log1(lP) ⟨φ, hL⟩ - log1(rP) ⟨φ, hR⟩))) := by
    obtain ⟨dL, _, vL⟩ := mOS.mp (eP _ ▸ hL); obtain ⟨dR, _, vR⟩ := mOS.mp (eP _ ▸ hR)
    rw [peq (eP leftShift) hL (eP leftShift ▸ hL), oSE dL vL, peq (eP rightShift) hR
      (eP rightShift ▸ hR), oSE dR vR]; exact ((vL.sub vR).const_smul I).congr fun _ ↦ by
      rw [← sum_sub_distrib, smul_sum]; refine sum_congr rfl fun k _ ↦ ?_; ext n
      change I * ((-c1(k)) * (leftShift ^ (k + 1)) φ n - (-c1(k)) * (rightShift ^ (k + 1)) φ n) =
        (I / ((k + 1 : ℕ) : ℂ)) * ((rightShift ^ (k + 1)) φ n - (leftShift ^ (k + 1)) φ n); ring
  exact ⟨fun φ ⟨hL, hR⟩ ↦ ⟨fun _ ↦ trivial, _, hc φ hL hR⟩, fun ⟨x, hL, hR⟩ ⟨_, _⟩ h ↦
    by cases h; exact (oSE _ (hc x hL hR)).symm⟩
theorem ell2Fin_le_galaponOp_domain : ell2Fin ≤ galaponOp.domain :=
  ell2Fin_le_dom_opLog_shifts.trans opLog_diff_le_galaponOp.1
theorem galaponOp_apply_coord (φ : galaponOp.domain) (n : ℕ) :
    galaponOp φ n = I * ∑' m : ℕ, if m = n then 0 else (φ : ell2) m / ((n : ℂ) - m) := by
  let f (m : ℕ) : ℂ := if m = n then 0 else (φ : ell2) m / ((n : ℂ) - m)
  refine tendsto_nhds_unique (serEv φ.2 (fun _ ↦ trivial) n)
    (((((sumDiv φ.1 n).hasSum.tendsto_sum_nat).comp ((tendsto_add_atTop_nat (n + 1)).congr
      fun K ↦ (show K + (n + 1) = n + K + 1 by omega))).const_mul I).congr' ?_)
  filter_upwards [Filter.mem_atTop (n : ℕ)] with K hK
  have hs := shiftSplit hK f; simp only [f, ↓reduceIte, sub_zero] at hs
  dsimp only [Function.comp_apply]; rw [← hs, mul_sum]; refine sum_congr rfl fun k _ ↦ ?_
  change I * ((if k + 1 ≤ n then f (n - (k + 1)) else 0) + f (n + (k + 1))) =
    (I / ((k + 1 : ℕ) : ℂ)) * ((rightShift ^ (k + 1)) φ.1 n - (leftShift ^ (k + 1)) φ.1 n)
  rw [rightShift_pow_apply, leftShift_pow_apply]
  by_cases h : k + 1 ≤ n <;> simp only [f, h, show n + (k + 1) ≠ n by omega, ↓reduceIte,
    show (n : ℂ) - ((n + (k + 1) : ℕ) : ℂ) = -(((k + 1 : ℕ) : ℂ)) by push_cast; ring]
  · simp only [show n - (k + 1) ≠ n by omega, ↓reduceIte,
      show (n : ℂ) - ((n - (k + 1) : ℕ) : ℂ) = ((k + 1 : ℕ) : ℂ) by rw [nsub h]; ring]; ring
  · ring
/-- The Galapon operator `T_G` on `L²(ℝ)` (Section 5.1, eq. `\label{G}`). -/
def galaponOpL2 : L2R →ₗ.[ℂ] L2R := unitaryConj wienerItoU.symm (galaponOp.domRestrict ell2Fin)
theorem galaponOpL2_domain :
    galaponOpL2.domain = span ℂ (Set.range (TauCeti.hermiteFunctionLp ℂ)) := by
  have hmap : Submodule.map (wienerItoU.toLinearEquiv : L2R →ₗ[ℂ] ell2)
      (span ℂ (Set.range (TauCeti.hermiteFunctionLp ℂ))) = ell2Fin := by
    rw [Submodule.map_span]; congr 1; ext y; simp [wienerItoU_hermiteFunctionLp]
  ext f; rw [galaponOpL2, uCD, LinearIsometryEquiv.symm_symm, LinearPMap.domRestrict_domain,
    inf_eq_left.mpr ell2Fin_le_galaponOp_domain, ← hmap, Submodule.mem_map]
  exact ⟨fun ⟨_, hg, h⟩ ↦ wienerItoU.injective h ▸ hg, fun hf ↦ ⟨f, hf, rfl⟩⟩
theorem wienerItoU_image_galaponOpL2_domain :
    (wienerItoU : L2R → ell2) '' (galaponOpL2.domain : Set L2R) = (ell2Fin : Set ell2) :=
  Set.ext fun y ↦ ⟨fun ⟨_, hx, h⟩ ↦ h ▸ (uCD.mp hx).1, fun hy ↦
    ⟨wienerItoU.symm y, uCD.mpr ⟨by simpa using hy, by simpa using ell2Fin_le_galaponOp_domain hy⟩,
      wienerItoU.apply_symm_apply y⟩⟩
/-- **Theorem 5.4(1) (`\label{UT}`):** `U T_G φ = L_G U φ` for all `φ ∈ D(T_G)`. -/
theorem galaponOp_unitaryEquiv_galaponOpL2 (φ : galaponOpL2.domain) :
    wienerItoU φ.1 ∈ galaponOp.domain ∧ wienerItoU (galaponOpL2 φ) =
      galaponOp ⟨wienerItoU φ.1, (mem_unitaryConj_domain_iff.mp φ.2).2⟩ :=
  ⟨(uCD.mp φ.2).2, (congrArg wienerItoU (uCA wienerItoU.symm (galaponOp.domRestrict ell2Fin)
    ⟨φ.1, φ.2⟩)).trans (wienerItoU.apply_symm_apply _)⟩
theorem inner_hermite_galaponOpL2 (φ : galaponOpL2.domain) (n : ℕ) :
    ⟪TauCeti.hermiteFunctionLp ℂ n, galaponOpL2 φ⟫_ℂ = I * ∑' m : ℕ,
      if m = n then 0 else ⟪TauCeti.hermiteFunctionLp ℂ m, φ.1⟫_ℂ / ((n : ℂ) - m) := by
  rw [← wienerItoU_apply, (galaponOp_unitaryEquiv_galaponOpL2 φ).2, galaponOp_apply_coord]
  simp only [wienerItoU_apply]
private theorem ci {V} [NormedAddCommGroup V] {u : ℝ → V} (h : Continuous u :=
    by fun_prop) : IntervalIntegrable u volume 0 (2 * π) := h.intervalIntegrable ..
private theorem exp2p (k : ℤ) : exp (I * (k : ℂ) * ((2 * π : ℝ) : ℂ)) = 1 :=
  (show I * (k : ℂ) * ((2 * π : ℝ) : ℂ) = (k : ℂ) * (2 * π * I) by push_cast; ring) ▸
    Complex.exp_int_mul_two_pi_mul_I k
private theorem hilbFin (N M : ℕ) (b c : ℕ → ℂ) :
    ‖∑ n ∈ range N, ∑ m ∈ range M, conj (b n) * (if m = n then 0 else I / ((n : ℂ) - m)) * c m‖ ^ 2
      ≤ π ^ 2 * (∑ n ∈ range N, ‖b n‖ ^ 2) * (∑ m ∈ range M, ‖c m‖ ^ 2) := by
  let τ : ℝ := 2 * π; let E (k : ℤ) (θ : ℝ) : ℂ := exp (I * (k : ℂ) * θ)
  let P (K : ℕ) (a : ℕ → ℂ) (θ : ℝ) : ℂ := ∑ n ∈ range K, a n * E n θ
  let f := P N b; let g := P M c; let w₀ (θ : ℝ) : ℂ := (θ : ℂ) - π
  let S := ∑ n ∈ range N, ∑ m ∈ range M, conj (b n) * (if m = n then 0 else I / ((n : ℂ) - m)) * c m
  have hint (k : ℤ) : ((2 * π : ℂ)⁻¹) * ∫ θ in (0 : ℝ)..τ, w₀ θ * E k θ =
      if k = 0 then 0 else -I / (k : ℂ) := by
    let dθ (θ : ℝ) := ofRealCLM.hasDerivAt (x := θ); by_cases hk : k = 0
    · subst hk; simp only [E, Int.cast_zero, mul_zero, zero_mul, exp_zero, mul_one, ↓reduceIte]
      rw [integral_eq_sub_of_hasDerivAt (f := fun t ↦ (w₀ t) ^ 2 / 2) (fun θ _ ↦
        ((((dθ θ).sub_const ↑π).pow 2).div_const 2).congr_deriv (by simp [w₀, ofRealCLM_apply]))
        ci]; simp [w₀]; ring
    · simp only [hk, ↓reduceIte]; have hkne : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
      rw [integral_eq_sub_of_hasDerivAt (f := fun t ↦ (w₀ t / (I * k) + ((k : ℂ) ^ 2)⁻¹) * E k t)
          (fun θ _ ↦ (((((dθ θ).sub_const ↑π).div_const (I * k)).add_const _).mul
            ((hasDerivAt_exp _).comp θ (by simpa using (dθ θ).const_mul (I * k)))).congr_deriv (by
              simp only [ofRealCLM_apply, ofReal_one, Function.comp_apply, w₀, E]
              field_simp [mul_ne_zero I_ne_zero hkne, hkne, I_ne_zero]; ring_nf; rw [I_sq]; ring))
          ci, show E k τ = 1 from exp2p k]
      simp only [E, w₀, mul_one, ofReal_zero, mul_zero, exp_zero]
      field_simp [ofReal_ne_zero.mpr pi_ne_zero, hkne, I_ne_zero]; push_cast; rw [I_sq]; ring
  have hwt (p q : ℕ) (u v : ℕ → ℂ) (w : ℝ → ℂ) (hw : Continuous w) :
      ∫ θ in (0 : ℝ)..τ, w θ * (conj (P p u θ) * P q v θ) = ∑ n ∈ range p, ∑ m ∈ range q,
        conj (u n) * v m * ∫ θ in (0 : ℝ)..τ, w θ * E ((m : ℤ) - n) θ := by
    simp_rw [show ∀ θ, w θ * (conj (P p u θ) * P q v θ) = ∑ n ∈ range p, ∑ m ∈ range q,
        conj (u n) * v m * (w θ * E ((m : ℤ) - n) θ) from fun θ ↦ by
      rw [map_sum, sum_mul_sum, mul_sum]; exact sum_congr rfl fun n _ ↦ (mul_sum ..).trans <|
        sum_congr rfl fun m _ ↦ by rw [map_mul, ← (show conj (E n θ) * E m θ = E ((m : ℤ) - n) θ by
          simp only [E, ← exp_conj, ← exp_add]; congr 1; simp; ring)]; ring]
    exact (integral_finsetSum fun _ _ ↦ ci).trans <| sum_congr rfl fun _ _ ↦
      (integral_finsetSum fun _ _ ↦ ci).trans (sum_congr rfl fun _ _ ↦ iCM _ _)
  have hnorm (K : ℕ) (a : ℕ → ℂ) :
      ∫ θ in (0 : ℝ)..τ, ‖P K a θ‖ ^ 2 = τ * ∑ n ∈ range K, ‖a n‖ ^ 2 :=
    Complex.ofReal_injective <| by
      rw [← intervalIntegral.integral_ofReal, show (fun θ : ℝ ↦ ((‖P K a θ‖ ^ 2 : ℝ) : ℂ)) =
          fun θ ↦ (1 : ℂ) * (conj (P K a θ) * P K a θ) from funext fun θ ↦ by
            rw [one_mul, mul_comm, mul_conj, normSq_eq_norm_sq],
        hwt K K a a _ continuous_const, ofReal_mul, ofReal_sum, mul_sum]
      refine sum_congr rfl fun n hn ↦ ?_; rw [sum_eq_single n (fun m _ hmn ↦ by
        simp_rw [one_mul]; rw [integral_exp_mul_complex (mul_ne_zero I_ne_zero
          (Int.cast_ne_zero.mpr (by omega : (m : ℤ) - n ≠ 0))), exp2p]; simp) (absurd hn)]
      simp [E, intervalIntegral.integral_const, real_smul, mul_comm (conj (a n)), mul_conj,
        normSq_eq_norm_sq]; ring
  have hid : S = ((2 * π : ℂ)⁻¹) * ∫ θ in (0 : ℝ)..τ, w₀ θ * (conj (f θ) * g θ) := by
    dsimp only [S, f, g]; rw [hwt N M b c w₀ (by fun_prop), mul_sum]
    refine sum_congr rfl fun n _ ↦ ?_; rw [mul_sum]; refine sum_congr rfl fun m _ ↦ ?_
    rw [mul_left_comm ((2 * π : ℂ)⁻¹), hint]; by_cases h : m = n; · subst h; simp
    · simp only [h, show (m : ℤ) - n ≠ 0 by omega, ↓reduceIte,
        show (((m : ℤ) - n : ℤ) : ℂ) = -((n : ℂ) - m) by push_cast; ring, div_neg]; ring
  have hpi : 0 ≤ τ := mul_nonneg two_pos.le pi_pos.le; let B := ∫ θ in (0 : ℝ)..τ, ‖f θ‖ * ‖g θ‖
  have hhalf : ‖S‖ ≤ B / 2 := by
    have hle1 : ‖∫ θ in (0 : ℝ)..τ, w₀ θ * (conj (f θ) * g θ)‖ ≤ π * B :=
      (intervalIntegral.norm_integral_le_integral_norm hpi).trans <|
        (integral_mono_on hpi ci ci fun θ hθ ↦ by
          simp only [w₀, norm_mul, ← ofReal_sub, norm_real, Real.norm_eq_abs, RCLike.norm_conj]
          exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
            (by positivity)).trans_eq (iCM _ _)
    simp only [hid, norm_mul, norm_inv, norm_ofNat, norm_real, Real.norm_of_nonneg pi_pos.le]
    exact (mul_le_mul_of_nonneg_left hle1 (by positivity)).trans_eq (by field_simp [pi_ne_zero])
  have hdisc := discrim_le_zero fun t : ℝ ↦ show 0 ≤ (τ * ∑ n ∈ range N, ‖b n‖ ^ 2) * (t * t) +
      (-2 * B) * t + (τ * ∑ m ∈ range M, ‖c m‖ ^ 2) by
    have h0 := integral_mono_on hpi ci ci fun θ _ ↦ show (2 * t) * (‖f θ‖ * ‖g θ‖) ≤
      (t * t) * ‖f θ‖ ^ 2 + ‖g θ‖ ^ 2 by nlinarith [sq_nonneg (t * ‖f θ‖ - ‖g θ‖)]
    rw [iCM, intervalIntegral.integral_add ci ci, iCM, hnorm, hnorm] at h0; linarith
  dsimp only [discrim, τ] at hdisc; nlinarith [pow_le_pow_left₀ (norm_nonneg _) hhalf 2]
/-- Explicit sharp bound `‖L_G φ‖ ≤ π ‖φ‖` for all `φ ∈ D(L_G)` (Theorem 5.4(2), `\label{UT}`). -/
theorem norm_galaponOp_le (φ : galaponOp.domain) : ‖galaponOp φ‖ ≤ π * ‖(φ : ell2)‖ := by
  set ψ : ell2 := galaponOp φ; have hle (u : ell2) (K : ℕ) : ∑ n ∈ range K, ‖u n‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    ell2_norm_sq_eq_tsum u ▸ (lSq u).sum_le_tsum _ fun _ _ ↦ sq_nonneg _
  have hN (N : ℕ) : (∑ n ∈ range N, ‖ψ n‖ ^ 2) ^ 2 ≤ π ^ 2 * ‖ψ‖ ^ 2 * ‖(φ : ell2)‖ ^ 2 := by
    have hC : Tendsto (fun M ↦ ∑ n ∈ range N, ∑ m ∈ range M, conj (ψ n) *
        (if m = n then 0 else I / ((n : ℂ) - m)) * (φ : ell2) m)
        atTop (𝓝 ((∑ n ∈ range N, ‖ψ n‖ ^ 2 : ℝ) : ℂ)) := by
      rw [ofReal_sum]; refine tendsto_finsetSum _ fun n _ ↦ ?_
      have hm := ((sumDiv φ.1 n).hasSum.tendsto_sum_nat).const_mul (conj (ψ n) * I)
      rw [show conj (ψ n) * I * (∑' m : ℕ, if m = n then 0 else (φ : ell2) m / ((n : ℂ) - m)) =
        ((‖ψ n‖ ^ 2 : ℝ) : ℂ) by rw [mul_assoc, ← galaponOp_apply_coord φ n, mul_comm, mul_conj,
          normSq_eq_norm_sq]] at hm
      exact hm.congr fun _ ↦ (mul_sum ..).trans (sum_congr rfl fun m _ ↦ by
        by_cases h : m = n <;> simp only [h, ↓reduceIte, mul_zero, zero_mul]; ring)
    have hn := hC.norm.pow 2; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hn
    exact le_of_tendsto hn (.of_forall fun M ↦ (hilbFin N M (fun n ↦ ψ n) (fun m ↦ φ.1 m)).trans
      (by have := hle ψ N; have := hle φ.1 M; gcongr))
  have hsq := (congrArg (· ^ 2) (ell2_norm_sq_eq_tsum ψ)).trans_le <|
    le_of_tendsto ((lSq ψ).hasSum.tendsto_sum_nat.pow 2) (.of_forall hN)
  by_contra h; rw [not_le] at h; nlinarith [sq_pos_of_pos (lt_of_le_of_lt (by positivity) h),
    show (π * ‖(φ : ell2)‖) ^ 2 < ‖ψ‖ ^ 2 by nlinarith [mul_nonneg pi_pos.le (norm_nonneg φ.1)]]
/-- **Theorem 5.4(2) (`\label{UT}`):** `L_G` is bounded on its domain. -/
theorem isBoundedOp_galaponOp : IsBoundedOp galaponOp := ⟨π, pi_pos.le, norm_galaponOp_le⟩
theorem isSymmetricOp_galaponOp : IsSymmetricOp galaponOp := by
  have hR : ∀ k : ℕ, adjoint (rightShift ^ k) = leftShift ^ k := Nat.rec adjoint_id fun k ih ↦ by
    rw [pow_succ', pow_succ]; exact (adjoint_comp _ _).trans (by rw [ih, rightShift_adjoint]; rfl)
  refine ⟨dense_ell2Fin.mono ell2Fin_le_galaponOp_domain, serAdj fun k u v ↦ ?_⟩
  change ⟪(I / ((k + 1 : ℕ) : ℂ)) • ((rightShift ^ (k + 1) - leftShift ^ (k + 1)) u.1), v.1⟫_ℂ =
    ⟪u.1, (I / ((k + 1 : ℕ) : ℂ)) • ((rightShift ^ (k + 1) - leftShift ^ (k + 1)) v.1)⟫_ℂ
  rw [inner_smul_left, inner_smul_right, sub_apply, sub_apply, inner_sub_left, inner_sub_right, ←
    adjoint_inner_left (rightShift ^ (k + 1)), ← adjoint_inner_left (leftShift ^ (k + 1)), hR,
    ← hR, adjoint_adjoint]; simp only [map_div₀, conj_I, map_natCast]; ring
private theorem eqNegI {ψ φ : ell2} {c : ℕ → ℂ} {S : ℂ} (hdiv : ¬ Summable fun n : ℕ ↦ ‖c n‖ ^ 2)
    (hval : ∀ n, ψ n = I * c n * S - I * φ n) : ψ = (-I) • φ := by
  have hS0 : S = 0 := by_contra fun hSne ↦ hdiv <| (((lSq (ψ + I • φ)).mul_left (‖S‖ ^ 2)⁻¹).congr
    fun n ↦ by simp only [coeFn_add, Pi.add_apply, smulAt, hval n, sub_add_cancel, norm_mul, norm_I,
      one_mul, mul_pow]; field_simp [(sq_pos_of_pos (norm_pos_iff.mpr hSne)).ne'])
  ext n; rw [smulAt, hval n, hS0]; ring
/-- **Theorem 5.5 (`\label{NLG}`):** `[N, L_G] φ = -i φ` on `D(N L_G) ∩ D(L_G N)`. -/
theorem opComm_numberOp_galaponOp (φ : Cm(galaponOp).domain) :
    Cm(galaponOp) φ = (-I) • (φ : ell2) := by
  obtain ⟨⟨hG, hNG⟩, ⟨hN, hGN⟩⟩ := mOC.mp φ.2
  have hsum : Summable (fun m : ℕ ↦ φ.1 m) := Summable.of_norm <| (sNA 1).mp <|
    (sumProd ((sNA 1).mpr (lSq (numberOp ⟨φ.1, hN⟩))) sqInv).congr fun k ↦ by
      change ‖((k + 1 : ℕ) : ℂ) * φ.1 (k + 1)‖ * |r1(k)| = _
      rw [norm_mul, Complex.norm_natCast, abs_of_nonneg (by positivity)]
      field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)]
  refine eqNegI (c := fun _ ↦ 1) (S := ∑' m, φ.1 m) (fun hs ↦ notSum1 (hs.congr fun _ ↦ by simp))
    fun n ↦ ?_; rw [opComm_apply hG hNG hN hGN]
  change (n : ℂ) * galaponOp ⟨φ.1, hG⟩ n - galaponOp ⟨numberOp ⟨φ.1, hN⟩, hGN⟩ n = _
  rw [galaponOp_apply_coord, galaponOp_apply_coord, ← mul_assoc, mul_comm (n : ℂ) I, mul_assoc,
    ← mul_sub, ← tsum_mul_left, ← ((sumDiv φ.1 n).mul_left (n : ℂ)).tsum_sub
      (sumDiv (numberOp ⟨φ.1, hN⟩) n), tsum_congr fun m ↦ show (n : ℂ) * (if m = n then 0 else
        φ.1 m / ((n : ℂ) - m)) - (if m = n then 0 else numberOp ⟨φ.1, hN⟩ m / ((n : ℂ) - m)) =
        φ.1 m - if m = n then φ.1 n else 0 by
      by_cases h : m = n; · subst h; simp
      · simp only [h, ↓reduceIte, sub_zero, numberOp_def, lpDiagonalOp_apply]
        field_simp [sub_ne_zero.mpr (Nat.cast_injective.ne (Ne.symm h))],
    hsum.tsum_sub (summable_of_ne_finset_zero (s := {n}) fun m hm ↦ by simp [by simpa using hm]),
    tsum_ite_eq]; ring
/-- The subspace `(1 - L*) ℓ²_fin = span {ξ_n - ξ_{n+1} | n ∈ ℕ}`. -/
def oneSubRightShiftEll2Fin : Submodule ℂ ell2 :=
  Submodule.map (LinearMap.id - rightShift.toLinearMap) ell2Fin
private theorem subRComm : oneSubRightShiftEll2Fin ≤ Cm(I • (log1(lP) - log1(rP))).domain := by
  rw [← (show Lg(fun _ ↦ 1) = I • (log1(lP) - log1(rP)) by rw [genGalaponOp, gSL1, gSR1]),
    oneSubRightShiftEll2Fin, Submodule.map_le_iff_le_comap]
  refine span_le.mpr ?_; rintro _ ⟨n, rfl⟩; simp only [SetLike.mem_coe, Submodule.mem_comap]
  exact (show ((LinearMap.id : ell2 →ₗ[ℂ] ell2) - rightShift.toLinearMap) (xi n) =
      ∑ m ∈ ({n, n + 1} : Finset ℕ), (if m = n then (1 : ℂ) else -1) • xi m by
    rw [sum_pair (by omega)]; simp [rightShift_xi, sub_eq_add_neg]) ▸ (commFin0 (g := fun _ ↦ 1)
      (fun _ ↦ one_ne_zero) fun _ ↦ sqInv.congr fun _ ↦ by simp).2 {n, n + 1} _ (by
        rw [sum_pair (by omega)]; simp)
theorem oneSubRightShiftEll2Fin_le_comm_domain : oneSubRightShiftEll2Fin ≤ Cm(galaponOp).domain :=
  fun φ hφ ↦ let ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := mOC.mp (subRComm hφ)
    mOC.mpr ⟨⟨opLog_diff_le_galaponOp.1 h1, (opLog_diff_le_galaponOp.2 (x := ⟨φ, h1⟩)
      (y := ⟨φ, opLog_diff_le_galaponOp.1 h1⟩) rfl) ▸ h2⟩, ⟨h3, opLog_diff_le_galaponOp.1 h4⟩⟩
theorem dense_oneSubRightShiftEll2Fin : Dense (oneSubRightShiftEll2Fin : Set ell2) := by
  rw [dense_iff_closure_eq]; simpa [Submodule.topologicalClosure_coe] using congrArg SetLike.coe <|
    (Submodule.orthogonal_eq_bot_iff (K := oneSubRightShiftEll2Fin.topologicalClosure)).mp <|
      (Submodule.eq_bot_iff _).mpr fun ψ hψ ↦ by
        have hψ' := Submodule.orthogonal_le oneSubRightShiftEll2Fin.le_topologicalClosure hψ
        have hc : ∀ n : ℕ, ψ n = ψ 0 := Nat.rec rfl fun n ih ↦ by
          have h0 : ⟪xi n - xi (n + 1), ψ⟫_ℂ = 0 := (Submodule.mem_orthogonal _ ψ).mp hψ' _
            ⟨xi n, subset_span ⟨n, rfl⟩, by simp [rightShift_xi]⟩
          rw [inner_sub_left, inner_xi_apply, inner_xi_apply, sub_eq_zero] at h0
          exact h0.symm.trans ih
        have h0 : ψ 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (tendsto_nhds_unique
          tendsto_const_nhds ((lSq ψ).congr fun n ↦ by rw [hc n]).tendsto_atTop_zero))
        ext n; rw [hc n, h0]; rfl
theorem dense_opComm_numberOp_galaponOp_domain : Dense (Cm(galaponOp).domain : Set ell2) :=
  dense_oneSubRightShiftEll2Fin.mono oneSubRightShiftEll2Fin_le_comm_domain
theorem isCCRDomain_numberOp_galaponOp : IsCCRDomain numberOp galaponOp Cm(galaponOp).domain :=
  ⟨neBot dense_opComm_numberOp_galaponOp_domain, le_rfl, opComm_numberOp_galaponOp⟩
theorem isTimeOperator_numberOp_galaponOp : IsTimeOperator numberOp galaponOp :=
  ⟨⟨isSelfAdjoint_numberOp, _, isCCRDomain_numberOp_galaponOp⟩, isSymmetricOp_galaponOp⟩
private theorem prodU1 {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ = 1) (n : ℕ) : ‖pG(g,n)‖ = 1 ∧ pG(g,n) ≠ 0 :=
  have h : ‖pG(g,n)‖ = 1 := by rw [norm_prod, prod_eq_one fun k _ ↦ hg k]
  ⟨h, norm_ne_zero_iff.mp (h.symm ▸ one_ne_zero)⟩
/-- **Lemma 5.8 (`\label{uni}`):** Unitary `V : ℓ² ≃ₗᵢ[ℂ] ℓ²` with `(V φ)_n = (∏_{k<n} g_k) φ_n`. -/
def phaseUnitary (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ = 1) : ell2 ≃ₗᵢ[ℂ] ell2 :=
  let mk (h : ℕ → ℂ) (hh : ∀ n, ‖h n‖ = 1) : ell2 →ₗ[ℂ] ell2 :=
    { toFun := fun φ ↦ mkEll2 (fun n ↦ pG(h,n) * φ n)
        ((lSq φ).congr fun n ↦ by rw [norm_mul, (prodU1 hh n).1, one_mul])
      map_add' := fun _ _ ↦ by ext n; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext n; simp [coeFn_smul]; ring }
  { toLinearEquiv := LinearEquiv.ofLinearMap (mk g hg) (mk (fun n ↦ (g n)⁻¹) fun n ↦ by simp [hg n])
      (by ext φ n; change pG(g,n) * (pG(fun k ↦ (g k)⁻¹,n) * φ n) = _
          rw [← mul_assoc, prod_inv_distrib, mul_inv_cancel₀ (prodU1 hg n).2, one_mul]; rfl)
      (by ext φ n; change pG(fun k ↦ (g k)⁻¹,n) * (pG(g,n) * φ n) = _
          rw [← mul_assoc, prod_inv_distrib, inv_mul_cancel₀ (prodU1 hg n).2, one_mul]; rfl)
    norm_map' := fun φ ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [ell2_norm_sq_eq_tsum, ell2_norm_sq_eq_tsum]; exact tsum_congr fun n ↦ by
        change ‖pG(g,n) * φ n‖ ^ 2 = _; rw [norm_mul, (prodU1 hg n).1, one_mul] }
@[simp] theorem phaseUnitary_apply (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ = 1) (φ : ell2) (n : ℕ) :
    phaseUnitary g hg φ n = pG(g,n) * φ n := rfl
@[simp] theorem phaseUnitary_symm_apply (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ = 1) (φ : ell2) (n : ℕ) :
    (phaseUnitary g hg).symm φ n = pG(g,n)⁻¹ * φ n := congrArg (· * φ n) (prod_inv_distrib g)
theorem gShiftLeft_eq_unitaryConj (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ = 1) :
    gL(g) = unitaryConj (phaseUnitary g hg).symm lP :=
  lExt (by ext _; exact ⟨fun _ ↦ uCD.mpr trivial, fun _ ↦ mem_opCompDomain_iff.mpr
    ⟨trivial, diagU hg _⟩⟩) fun φ _ _ ↦ by
    ext n; rw [uCA, phaseUnitary_symm_apply]
    change g n * φ (n + 1) = pG(g,n)⁻¹ * (pG(g,n + 1) * φ (n + 1))
    rw [prod_range_succ, ← mul_assoc, inv_mul_cancel_left₀ (prodU1 hg n).2]
theorem gShiftRight_eq_unitaryConj (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ = 1) :
    gR(g) = unitaryConj (phaseUnitary g hg).symm rP :=
  lExt (by ext _; exact ⟨fun _ ↦ uCD.mpr trivial, fun _ ↦ mem_opCompDomain_iff.mpr
    ⟨diagU (fun n ↦ by simp [hg n]) _, trivial⟩⟩) fun φ _ _ ↦ by
    ext n; rw [uCA, phaseUnitary_symm_apply]; cases n with
    | zero => change (0 : ℂ) = _ * 0; rw [mul_zero]
    | succ m =>
      change (g m)⁻¹ * φ m = pG(g,m + 1)⁻¹ * (pG(g,m) * φ m)
      rw [prod_range_succ]; field_simp [(prodU1 hg m).2, norm_ne_zero_iff.mp (hg m ▸ one_ne_zero)]
theorem genGalaponOp_eq_unitaryConj (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ = 1) :
    Lg(g) = unitaryConj (phaseUnitary g hg).symm (I • (log1(lP) - log1(rP))) := by
  let U := (phaseUnitary g hg).symm
  have hlin (A B : ell2 →ₗ.[ℂ] ell2) : unitaryConj U (I • (A - B)) =
      I • (unitaryConj U A - unitaryConj U B) :=
    lExt (by ext _; exact uCD.trans (and_congr uCD.symm uCD.symm)) fun x _ h₂ ↦ by
      rw [uCA]; change U (I • (A ⟨U.symm x, _⟩ - B ⟨U.symm x, _⟩)) =
        I • (unitaryConj U A ⟨x, h₂.1⟩ - unitaryConj U B ⟨x, h₂.2⟩)
      rw [uCA, uCA, map_smul, map_sub]
  have hlog (T : ell2 →L[ℂ] ell2) : unitaryConj U log1(pm(T)) = log1(unitaryConj U pm(T)) := by
    let T' := U.conjStarAlgEquiv T
    have hT' : unitaryConj U pm(T) = pm(T') := lExt (by ext _; simp) fun x h₁ _ ↦
      (uCA U _ ⟨x, h₁⟩).trans (U.conjStarAlgEquiv_apply_apply T x).symm
    have hc (x : ell2) (K : ℕ) : U (∑ k ∈ range K, ((-c1(k)) • pm(T ^ (k + 1))) ⟨U.symm x, trivial⟩)
        = ∑ k ∈ range K, ((-c1(k)) • pm(T' ^ (k + 1))) ⟨x, trivial⟩ :=
      (map_sum U _ _).trans <| sum_congr rfl fun k _ ↦ by
        change U ((-c1(k)) • (T ^ (k + 1)) (U.symm x)) = (-c1(k)) • (T' ^ (k + 1)) x
        dsimp only [T']; rw [map_smul, ← map_pow U.conjStarAlgEquiv, U.conjStarAlgEquiv_apply_apply]
    rw [hT', opLog_oneSubOp, opLog_oneSubOp]; simp_rw [pmPow]; exact lExt (by
      ext x; simp only [uCD, opSeries_domain, mem_opSeriesDomain_iff]
      exact ⟨fun ⟨_, L, hL⟩ ↦ ⟨fun _ ↦ trivial, U L, ((U.continuous.tendsto L).comp hL).congr
          (hc x)⟩, fun ⟨_, L, hL⟩ ↦ ⟨fun _ ↦ trivial, U.symm L, ((U.symm.continuous.tendsto L).comp
          hL).congr fun K ↦ by simp only [Function.comp_apply, ← hc x K, U.symm_apply_apply]⟩⟩)
      fun x h₁ _ ↦ let ⟨hd, L, hL⟩ := mOS.mp (uCD.mp h₁); by rw [uCA, oSE hd hL,
        oSE (fun _ ↦ trivial) (((U.continuous.tendsto L).comp hL).congr (hc x))]
  rw [hlin, hlog, hlog, ← gShiftLeft_eq_unitaryConj g hg, ← gShiftRight_eq_unitaryConj g hg]; rfl
private theorem genApp {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ = 1) {φ : ell2} (hφ : φ ∈ Lg(g).domain) :
    ∃ hV : phaseUnitary g hg φ ∈ galaponOp.domain,
      phaseUnitary g hg (Lg(g) ⟨φ, hφ⟩) = galaponOp ⟨phaseUnitary g hg φ, hV⟩ :=
  have h' := genGalaponOp_eq_unitaryConj g hg ▸ hφ; ⟨opLog_diff_le_galaponOp.1 (uCD.mp h'), by
    rw [peq (genGalaponOp_eq_unitaryConj g hg) hφ h', uCA, LinearIsometryEquiv.apply_symm_apply]
    exact opLog_diff_le_galaponOp.2 rfl⟩
/-- **Lemma 5.8 (`\label{uni}`):** `L_g` is unitarily equivalent to `L_G` on `ℓ²_fin`. -/
theorem genGalaponOp_unitaryEquiv_galaponOp_on_ell2Fin (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ = 1)
    (φ : ell2Fin) : ∃ (h₁ : φ.1 ∈ Lg(g).domain) (h₂ : phaseUnitary g hg φ.1 ∈ galaponOp.domain),
      phaseUnitary g hg (Lg(g) ⟨φ.1, h₁⟩) = galaponOp ⟨phaseUnitary g hg φ.1, h₂⟩ :=
  let V := phaseUnitary g hg
  have h₁ : φ.1 ∈ Lg(g).domain := (genGalaponOp_eq_unitaryConj g hg).symm ▸ uCD.mpr
    (ell2Fin_le_dom_opLog_shifts <| span_induction (fun _ ⟨m, hm⟩ ↦ hm ▸ (show V (xi m) =
      pG(g,m) • xi m by ext n; simp only [V, phaseUnitary_apply, smulAt, xi_apply]
                        split_ifs with h <;> simp [h]) ▸ smul_mem _ _ (subset_span ⟨m, rfl⟩))
      (V.map_zero.symm ▸ ell2Fin.zero_mem) (fun _ _ _ _ ↦ V.map_add _ _ ▸ ell2Fin.add_mem)
      (fun c _ _ ↦ V.map_smul c _ ▸ ell2Fin.smul_mem c) φ.2); ⟨h₁, genApp hg h₁⟩
theorem norm_genGalaponOp_le (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ = 1) (φ : Lg(g).domain) :
    ‖Lg(g) φ‖ ≤ π * ‖(φ : ell2)‖ := let V := phaseUnitary g hg; let ⟨hV, hEq⟩ := genApp hg φ.2
  V.norm_map _ ▸ hEq ▸ by simpa [V.norm_map] using norm_galaponOp_le ⟨_, hV⟩
private theorem commGen {g : ℕ → ℂ} (hg : ∀ n, g n ≠ 0) (φ : Cm(Lg(g)).domain) :
    ∃ S : ℂ, Tendsto (fun M ↦ ∑ m ∈ range M, pG(g,m) * (φ : ell2) m) atTop (𝓝 S) ∧
      ∀ n : ℕ, Cm(Lg(g)) φ n = I * pG(g,n)⁻¹ * S - I * (φ : ell2) n := by
  let wf (m : ℕ) := pG(g,m) * φ.1 m; let AL := log1(gL(g)); let AR := log1(gR(g))
  have ev (A : ell2 →ₗ.[ℂ] ell2) {x} (hx : x ∈ log1(A).domain) (n : ℕ) :
      ∃ hd : ∀ k, x ∈ (A.pow (k + 1)).domain, Tendsto (fun K ↦
        ∑ k ∈ range K, (-c1(k)) * A.pow (k + 1) ⟨x, hd k⟩ n) atTop (𝓝 (log1(A) ⟨x, hx⟩ n)) :=
    have h' : x ∈ (opSeries fun k ↦ (-c1(k)) • A.pow (k + 1)).domain := opLog_oneSubOp A ▸ hx
    let ⟨hd, _, _⟩ := mOS.mp h'; ⟨hd, peq (opLog_oneSubOp A) hx h' ▸ serEv h' hd n⟩
  obtain ⟨⟨hG, hNG⟩, ⟨hN, hGN⟩⟩ := mOC.mp φ.2
  have ht (n : ℕ) : Tendsto (fun K ↦ I * pG(g,n)⁻¹ * (∑ m ∈ range (n + K + 1), wf m) - I * φ.1 n)
      atTop (𝓝 (Cm(Lg(g)) φ n)) := by
    obtain ⟨_, hL⟩ := ev _ hG.1 n; obtain ⟨_, hR⟩ := ev _ hG.2 n
    obtain ⟨_, hNL⟩ := ev _ hGN.1 n; obtain ⟨_, hNR⟩ := ev _ hGN.2 n
    have hcomb := (((hL.sub hR).const_mul (n : ℂ)).sub (hNL.sub hNR)).const_mul I
    rw [show I * ((n : ℂ) * (AL ⟨φ.1, hG.1⟩ n - AR ⟨φ.1, hG.2⟩ n) -
        (AL ⟨numberOp ⟨φ.1, hN⟩, hGN.1⟩ n - AR ⟨numberOp ⟨φ.1, hN⟩, hGN.2⟩ n)) = Cm(Lg(g)) φ n by
      rw [opComm_apply hG hNG hN hGN]; change _ = (n : ℂ) * (I * (AL ⟨_, hG.1⟩ n - AR ⟨_, hG.2⟩ n))
        - I * (AL ⟨_, hGN.1⟩ n - AR ⟨_, hGN.2⟩ n); ring] at hcomb
    refine hcomb.congr' ?_; filter_upwards [eventually_ge_atTop n] with K hK
    rw [← sum_sub_distrib, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum,
      ← (show I * pG(g,n)⁻¹ * ((∑ m ∈ range (n + K + 1), wf m) - wf n) =
          I * pG(g,n)⁻¹ * (∑ m ∈ range (n + K + 1), wf m) - I * φ.1 n by
        rw [mul_sub]; congr 1; dsimp only [wf]; rw [mul_assoc, inv_mul_cancel_left₀ (pNe hg n)]),
      ← shiftSplit hK wf, mul_sum]; refine sum_congr rfl fun k _ ↦ ?_
    have hk0 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [gSLp, gSRp, gSLp, gSRp, pShift hg n (k + 1)]
    by_cases hle : k + 1 ≤ n <;> simp only [hle, ↓reduceIte, numberOp_def, lpDiagonalOp_apply, wf]
    · rw [pShift hg (n - (k + 1)) (k + 1), Nat.sub_add_cancel hle, mul_inv, inv_inv, nsub hle]
      field_simp [hk0]; push_cast; ring
    · field_simp [hk0]; push_cast; ring
  have hS : Tendsto (fun M ↦ ∑ m ∈ range M, wf m) atTop (𝓝 ((-I) * (Cm(Lg(g)) φ 0 + I * φ.1 0))) :=
    (tendsto_add_atTop_iff_nat 1).mp ((((ht 0).add tendsto_const_nhds).const_mul (-I)).congr fun K ↦
      by simp only [prod_range_zero, inv_one, mul_one, zero_add]
         linear_combination (-(∑ m ∈ range (K + 1), wf m)) * I_sq)
  exact ⟨_, hS, fun n ↦ tendsto_nhds_unique (ht n) (((hS.comp ((tendsto_add_atTop_nat (n + 1)).congr
    fun K ↦ (show K + (n + 1) = n + K + 1 by omega))).const_mul _).sub tendsto_const_nhds)⟩
/-- Unconditional Theorem 5.9(1) (`\label{N_Lg}`) on the zero-weighted-sum subspace. -/
theorem opComm_numberOp_genGalaponOp_of_tendsto_zero {g : ℕ → ℂ} (hg : ∀ n, g n ≠ 0)
    (φ : Cm(Lg(g)).domain) (hsum0 : Tendsto (fun M ↦ ∑ m ∈ range M, pG(g,m) * (φ : ell2) m)
      atTop (𝓝 0)) : Cm(Lg(g)) φ = (-I) • (φ : ell2) := let ⟨S, hS, hval⟩ := commGen hg φ
  by ext n; rw [smulAt, hval n, tendsto_nhds_unique hS hsum0]; ring
/-- **Theorem 5.9(1) (`\label{N_Lg}`, repaired):** `[N, L_g] φ = -i φ` on `D(N L_g) ∩ D(L_g N)`. -/
theorem opComm_numberOp_genGalaponOp {g : ℕ → ℂ} (hg : ∀ n, g n ≠ 0)
    (hdiv : ¬ Summable fun n : ℕ ↦ ‖pG(g,n)‖⁻¹ ^ 2) (φ : Cm(Lg(g)).domain) :
    Cm(Lg(g)) φ = (-I) • (φ : ell2) :=
  let ⟨_, _, hval⟩ := commGen hg φ; eqNegI (fun hs ↦ hdiv (hs.congr fun _ ↦ by simp)) hval
/-- **Theorem 5.9(2) (`\label{N_Lg}`):** Density of `D(N L_g) ∩ D(L_g N)` when `|g_n| = 1`. -/
theorem dense_opComm_numberOp_genGalaponOp_domain (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ = 1) :
    Dense (Cm(Lg(g)).domain : Set ell2) := by
  let U := (phaseUnitary g hg).symm; let L₀ := I • (log1(lP) - log1(rP))
  have hE := genGalaponOp_eq_unitaryConj g hg
  have hNd x (hx : x ∈ numberOp.domain) : U x ∈ numberOp.domain :=
    (mLD _ _).mpr <| ((mLD _ _).mp hx).congr fun n ↦ by simp [U, (prodU1 hg n).1]
  have hNa x (hx : x ∈ numberOp.domain) : numberOp ⟨U x, hNd x hx⟩ = U (numberOp ⟨x, hx⟩) := by
    ext n; simp only [numberOp_def, lpDiagonalOp_apply, U, phaseUnitary_symm_apply]; ring
  refine (U.surjective.denseRange.dense_image U.continuous dense_oneSubRightShiftEll2Fin).mono ?_
  rintro _ ⟨x, hx, rfl⟩; obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := mOC.mp (subRComm hx)
  have h1' : U x ∈ (unitaryConj U L₀).domain := uCD.mpr (by rwa [U.symm_apply_apply])
  refine mOC.mpr ⟨⟨hE.symm ▸ h1', ?_⟩,
    ⟨hNd x h3, hNa x h3 ▸ hE.symm ▸ uCD.mpr (by rwa [U.symm_apply_apply])⟩⟩
  rw [(peq hE (hE.symm ▸ h1') h1').trans (uCA U L₀ _),
    congrArg L₀ (Subtype.ext (U.symm_apply_apply x) : ⟨U.symm (U x), _⟩ = ⟨x, h1⟩)]; exact hNd _ h2
theorem isCCRDomain_numberOp_genGalaponOp (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ = 1) :
    IsCCRDomain numberOp Lg(g) Cm(Lg(g)).domain :=
  ⟨neBot (dense_opComm_numberOp_genGalaponOp_domain g hg), le_rfl,
    opComm_numberOp_genGalaponOp (fun n ↦ norm_ne_zero_iff.mp (by rw [hg n]; exact one_ne_zero))
      (fun hs ↦ notSum1 (hs.congr fun n ↦ by rw [(prodU1 hg n).1]; norm_num))⟩
/-- **Theorem 5.9(2) (`\label{N_Lg}`):** For `|g_n| = 1`, `L_g` is a bounded time operator. -/
theorem isBoundedOp_and_isTimeOperator_genGalaponOp (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ = 1) :
    IsBoundedOp Lg(g) ∧ IsTimeOperator numberOp Lg(g) := by
  refine ⟨⟨π, pi_pos.le, norm_genGalaponOp_le g hg⟩,
    ⟨isSelfAdjoint_numberOp, _, isCCRDomain_numberOp_genGalaponOp g hg⟩,
    (dense_opComm_numberOp_genGalaponOp_domain g hg).mono fun _ h ↦ (mOC.mp h).1.1, fun u v ↦ ?_⟩
  obtain ⟨hu, hEu⟩ := genApp hg u.2; obtain ⟨hv, hEv⟩ := genApp hg v.2
  rw [← (phaseUnitary g hg).inner_map_map (Lg(g) u) v.1, ← (phaseUnitary g hg).inner_map_map u.1
    (Lg(g) v), hEu, hEv]; exact isSymmetricOp_galaponOp.2 ⟨_, hu⟩ ⟨_, hv⟩
/-- Formal adjointness `L_g ⊂ (L_{ḡ⁻¹})*` (proof of Corollary 5.10). -/
theorem genGalaponOp_isFormalAdjoint (g : ℕ → ℂ) :
    Lg(g).IsFormalAdjoint Lg(fun n ↦ (conj (g n))⁻¹) := by
  let g' (n : ℕ) : ℂ := (conj (g n))⁻¹
  have hLR (h : ℕ → ℂ) : log1(gL(h)).IsFormalAdjoint log1(gR(fun n ↦ (conj (h n))⁻¹)) := by
    let h' n := (conj (h n))⁻¹; rw [opLog_oneSubOp, opLog_oneSubOp]; exact serAdj fun k u v ↦ by
      change ⟪(-c1(k)) • gL(h).pow (k + 1) u, v.1⟫_ℂ = ⟪u.1, (-c1(k)) • gR(h').pow (k + 1) v⟫_ℂ
      rw [inner_smul_left, inner_smul_right, map_neg, map_inv₀, map_natCast]; congr 1
      let w := gR(h').pow (k + 1) v; have hs := lp.summable_inner (𝕜 := ℂ) u.1 w
      have h0 : ∑ i ∈ range (k + 1), ⟪u.1 i, w i⟫_ℂ = 0 := sum_eq_zero fun i hi ↦ by
        simp only [w, gSRp, Nat.not_le.mpr (mem_range.mp hi), ↓reduceIte, inner_zero_right]
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← hs.sum_add_tsum_nat_add (k + 1), h0, zero_add]
      exact tsum_congr fun n ↦ by simp only [w, h', gSLp, gSRp, Nat.le_add_left, ↓reduceIte,
        Nat.add_sub_cancel, RCLike.inner_apply, map_mul, map_prod, prod_inv_distrib, inv_inv]; ring
  intro u v; have hEq : log1(gR(fun n ↦ (conj (g' n))⁻¹)) = log1(gR(g)) := by
    rw [show (fun n ↦ (conj (g' n))⁻¹) = g by ext; simp [g']]
  have hu2 := hEq.symm ▸ u.2.2; have hc := congrArg (starRingEnd ℂ) (hLR g' ⟨v.1, v.2.1⟩ ⟨u.1, hu2⟩)
  simp only [inner_conj_symm] at hc
  change ⟪I • (log1(gL(g)) ⟨u.1, u.2.1⟩ - log1(gR(g)) ⟨u.1, u.2.2⟩), v.1⟫_ℂ =
    ⟪u.1, I • (log1(gL(g')) ⟨v.1, v.2.1⟩ - log1(gR(g')) ⟨v.1, v.2.2⟩)⟫_ℂ
  rw [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    hLR g ⟨u.1, u.2.1⟩ ⟨v.1, v.2.2⟩, ← peq hEq hu2 u.2.2, hc, conj_I]; ring
private theorem polyProps {g : ℕ → ℂ} {n₀ : ℕ} {c₁ c₂ d₁ d₂ : ℝ} (hc₁ : 0 < c₁) (hd₁' : d₁ < 1 / 2)
    (hd₂' : d₂ < 1 / 2) (hbound : ∀ n > n₀, c₁ * (n : ℝ) ^ (-d₁) ≤ ∏ k ∈ range (n + 1), ‖g k‖ ∧
      ∏ k ∈ range (n + 1), ‖g k‖ ≤ c₂ * (n : ℝ) ^ d₂) :
    (∀ k : ℕ, g k ≠ 0) ∧ (¬ Summable fun n : ℕ ↦ ‖pG(g,n)‖⁻¹ ^ 2) ∧ ell2Fin ≤ Lg(g).domain ∧
      ∀ (s : Finset ℕ) (c : ℕ → ℂ), (∑ m ∈ s, c m * pG(g,m)) = 0 →
        (∑ m ∈ s, c m • xi m) ∈ Cm(Lg(g)).domain := by
  have hg_ne (k : ℕ) : g k ≠ 0 := fun hk ↦ by
    let n := max (n₀ + 1) k; have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have h0 : ∏ j ∈ range (n + 1), ‖g j‖ = 0 :=
      prod_eq_zero (i := k) (mem_range.mpr (by omega)) (by simp [hk])
    linarith [(hbound n (by omega)).1, mul_pos hc₁ (rpow_pos_of_pos hn (-d₁))]
  have hdiv : ¬ Summable fun n : ℕ ↦ ‖pG(g,n)‖⁻¹ ^ 2 := fun hs ↦
    not_lt.mpr (by linarith : 2 * d₂ ≤ 1) <| summable_nat_rpow_inv.mp <| (sNA (n₀ + 1)).mp <|
      ((((sNA (n₀ + 2)).mpr hs).mul_left (c₂ ^ 2)).congr fun n ↦ by
        rw [show n + (n₀ + 2) = n + (n₀ + 1) + 1 by omega]).of_nonneg_of_le (fun _ ↦ by positivity)
        fun n ↦ by
          let r := n + (n₀ + 1); have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
          have h2 := (norm_prod (range (r + 1)) g).trans_le (hbound r (by omega)).2
          have hp : 0 < ‖pG(g,r + 1)‖ := norm_pos_iff.mpr (pNe hg_ne _)
          rw [mul_comm 2 d₂, rpow_mul hr.le, rpow_two, ← inv_pow, ← mul_pow]
          exact pow_le_pow_left₀ (by positivity) (by rw [← div_eq_mul_inv, le_div_iff₀ hp,
            inv_mul_le_iff₀ (rpow_pos_of_pos hr _), mul_comm]; exact h2) 2
  have hmain (d : ℕ) : Summable fun k : ℕ ↦ ‖pG(g,k + d + 1)⁻¹‖ ^ 2 * r1(k) ^ 2 :=
    (sNA (n₀ + 1)).mp <| (((sNA (n₀ + 1 + d)).mpr (summable_nat_rpow_inv.mpr (by linarith :
      1 < 2 - 2 * d₁))).mul_left ((c₁⁻¹ * (d + 1)) ^ 2)).of_nonneg_of_le (fun _ ↦ by positivity)
        fun k ↦ by
      let r := k + (n₀ + 1) + d; have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
      have hi : ‖pG(g,r + 1)‖⁻¹ ≤ c₁⁻¹ * (r : ℝ) ^ d₁ := by
        rw [norm_prod, mul_comm c₁⁻¹]; simpa [mul_inv, rpow_neg hr.le] using inv_anti₀
          (mul_pos hc₁ (rpow_pos_of_pos hr _)) (hbound r (by omega)).1
      have hk : ((k + (n₀ + 1) + 1 : ℕ) : ℝ)⁻¹ ≤ (d + 1 : ℝ) * (r : ℝ)⁻¹ := by
        rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hr]
        exact_mod_cast (by dsimp [r]; nlinarith : 1 * r ≤ (d + 1) * (k + (n₀ + 1) + 1))
      rw [show k + (n₀ + 1) + d + 1 = r + 1 from rfl, ← mul_pow, norm_inv]
      refine (pow_le_pow_left₀ (by positivity)
        (mul_le_mul hi hk (by positivity) (by positivity)) 2).trans_eq ?_
      rw [show c₁⁻¹ * (r : ℝ) ^ d₁ * ((d + 1 : ℝ) * (r : ℝ)⁻¹) = c₁⁻¹ * (d + 1 : ℝ) *
          (r : ℝ) ^ (d₁ - 1) by rw [Real.rpow_sub hr, Real.rpow_one, div_eq_mul_inv]; ring,
        mul_pow, ← rpow_two ((r : ℝ) ^ (d₁ - 1)), ← rpow_mul hr.le,
        show k + (n₀ + 1 + d) = r by omega, ← rpow_neg hr.le]; congr 2; ring
  exact ⟨hg_ne, hdiv, commFin0 hg_ne hmain⟩
/-- **Corollary 5.10:** Under `c₁ n^{-d₁} ≤ ∏_{k=0}^n |g_k| ≤ c₂ n^{d₂}` (`n > n₀`,
`0 < d₁, d₂ < 1/2`), the symmetrization `(L_g + L_{ḡ⁻¹}) / 2` is a time operator of `N`. -/
theorem isTimeOperator_symmetrized_genGalaponOp (g : ℕ → ℂ)
    (hbound : ∃ (n₀ : ℕ) (c₁ c₂ d₁ d₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ 0 < d₁ ∧ d₁ < 1 / 2 ∧
      0 < d₂ ∧ d₂ < 1 / 2 ∧ ∀ n : ℕ, n₀ < n → c₁ * (n : ℝ) ^ (-d₁) ≤ ∏ k ∈ range (n + 1), ‖g k‖ ∧
        ∏ k ∈ range (n + 1), ‖g k‖ ≤ c₂ * (n : ℝ) ^ d₂) :
    IsTimeOperator numberOp (((2 : ℂ)⁻¹) • (Lg(g) + Lg(fun n ↦ (conj (g n))⁻¹))) := by
  obtain ⟨n₀, c₁, c₂, d₁, d₂, hc₁, hc₂, _, hd₁', _, hd₂', hbound⟩ := hbound
  let g' n := (conj (g n))⁻¹; let L₁ := Lg(g); let L₂ := Lg(g'); let T := ((2 : ℂ)⁻¹) • (L₁ + L₂)
  obtain ⟨hg_ne, hdiv, hfin, hcomm⟩ := polyProps hc₁ hd₁' hd₂' hbound
  obtain ⟨hg'_ne, hdiv', hfin', hcomm'⟩ :=
    polyProps (g := g') (n₀ := n₀) (inv_pos.mpr hc₂) (c₂ := c₁⁻¹) hd₂' hd₁' fun n hn ↦ by
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega); refine ⟨?_, ?_⟩
      · rw [mul_comm c₂⁻¹]; simpa [g', prod_inv_distrib, mul_inv, rpow_neg hn0.le] using inv_anti₀
          (prod_pos fun k _ ↦ norm_pos_iff.mpr (hg_ne k)) (hbound n hn).2
      · rw [mul_comm c₁⁻¹]; simpa [g', prod_inv_distrib, mul_inv, rpow_neg hn0.le] using inv_anti₀
          (mul_pos hc₁ (rpow_pos_of_pos hn0 _)) (hbound n hn).1
  let D : Submodule ℂ ell2 := Cm(L₁).domain ⊓ Cm(L₂).domain
  have hD_le : D ≤ Cm(T).domain := fun φ ⟨h1, h2⟩ ↦
    let ⟨⟨a, b⟩, ⟨c, d⟩⟩ := mOC.mp h1; let ⟨⟨e, f⟩, ⟨_, k⟩⟩ := mOC.mp h2
    mOC.mpr ⟨⟨⟨a, e⟩, numberOp.domain.smul_mem _ (numberOp.domain.add_mem b f)⟩, ⟨c, ⟨d, k⟩⟩⟩
  have hD_ccr (φ : D) : Cm(T) ⟨φ.1, hD_le φ.2⟩ = (-I) • φ.1 := by
    obtain ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩ := mOC.mp φ.2.1; obtain ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩ := mOC.mp φ.2.2
    have hNT : T ⟨φ.1, ⟨a1, a2⟩⟩ ∈ numberOp.domain := smul_mem _ _ (numberOp.domain.add_mem b1 b2)
    rw [opComm_apply (⟨a1, a2⟩ : φ.1 ∈ T.domain) hNT c1 ⟨d1, d2⟩,
      show numberOp ⟨T ⟨φ.1, ⟨a1, a2⟩⟩, hNT⟩ = ((2 : ℂ)⁻¹) • (numberOp ⟨L₁ ⟨φ.1, a1⟩, b1⟩ +
        numberOp ⟨L₂ ⟨φ.1, a2⟩, b2⟩) by rw [← numberOp.map_add, ← numberOp.map_smul]; rfl]
    change ((2 : ℂ)⁻¹) • (_ + _) - ((2 : ℂ)⁻¹) • (L₁ ⟨_, d1⟩ + L₂ ⟨_, d2⟩) = _
    rw [← smul_sub, add_sub_add_comm, ← opComm_apply a1 b1 c1 d1,
      opComm_numberOp_genGalaponOp hg_ne hdiv ⟨_, φ.2.1⟩, ← opComm_apply a2 b2 c2 d2,
      opComm_numberOp_genGalaponOp hg'_ne hdiv' ⟨_, φ.2.2⟩, ← two_smul ℂ, smul_smul]; simp
  have hD_ne : D ≠ ⊥ := fun hbot ↦ by
    let a := g 0; let b := g 0 * g 1; let a' := g' 0; let b' := g' 0 * g' 1
    have h0 (n : ℕ) (f : ℕ → ℂ) (h1 : ∑ m ∈ range n, f m * pG(g,m) = 0)
        (h2 : ∑ m ∈ range n, f m * pG(g',m) = 0) : ∑ m ∈ range n, f m • xi m = 0 :=
      (Submodule.mem_bot ℂ).mp (hbot ▸ ⟨hcomm _ f h1, hcomm' _ f h2⟩)
    by_cases heq : a = a'
    · have h := congrArg (fun x : ell2 ↦ x 1) (h0 2 (fun | 0 => -a | 1 => 1 | _ => 0)
        (by simp [sum_range_succ, a]) (by simp [sum_range_succ, show g' 0 = a from heq.symm]))
      rw [lpSum] at h; simp [coeFn_smul, xi_apply] at h
    · let f : ℕ → ℂ := fun | 0 => a * b' - b * a' | 1 => b - b' | _ => a' - a
      have h := congrArg (fun x : ell2 ↦ x 2) (h0 3 f
        (by simp [f, sum_range_succ, prod_range_succ, a, b]; ring)
        (by simp [f, sum_range_succ, prod_range_succ, a', b']; ring))
      rw [lpSum] at h; simp [f, coeFn_smul, xi_apply, sub_eq_zero] at h; exact heq h.symm
  refine ⟨⟨isSelfAdjoint_numberOp, D, hD_ne, hD_le, hD_ccr⟩,
    dense_ell2Fin.mono (le_inf hfin hfin'), fun u v ↦ ?_⟩; have fa := genGalaponOp_isFormalAdjoint g
  change ⟪((2 : ℂ)⁻¹) • (L₁ ⟨u.1, u.2.1⟩ + L₂ ⟨u.1, u.2.2⟩), v.1⟫_ℂ =
    ⟪u.1, ((2 : ℂ)⁻¹) • (L₁ ⟨v.1, v.2.1⟩ + L₂ ⟨v.1, v.2.2⟩)⟫_ℂ
  rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, fa ⟨_, u.2.1⟩ ⟨_, v.2.2⟩,
    show ⟪L₂ ⟨u.1, u.2.2⟩, v.1⟫_ℂ = ⟪u.1, L₁ ⟨v.1, v.2.1⟩⟫_ℂ by simpa [inner_conj_symm] using
      (congrArg (starRingEnd ℂ) (fa ⟨_, v.2.1⟩ ⟨_, u.2.2⟩)).symm]
  simp only [map_inv₀, map_ofNat]; ring
end Papers.arxiv_2404_12286
end
