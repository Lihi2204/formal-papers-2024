module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seamus Albion, Theresia Eisenkölbl, Ilse
   Fischer, Moritz Gangl, Hans Höngesberg, Christian Krattenthaler, Martin Rubey, "A
   Generalization of Conjugation of Integer Partitions", arXiv:2407.16043,
   https://arxiv.org/abs/2407.16043, DOI: https://doi.org/10.37236/13489. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16043.PartitionReduce
public import Papers.arxiv_2407_16043.QBinomialIdentity
public import Papers.arxiv_2407_16043.QPochhammerInverse

/-!
# Multivariate Partition Series and Empty-Remainder Generating Function (`arXiv:2407.16043`)

Multivariate formal power series in `MvPowerSeries (Fin 3) A` (with $q = X_0$, $R = X_1$,
$C = X_2$, and $Q = q^s$) enumerating integer partitions $\lambda$ with fixed remainder sequence
$\boldsymbol{\rho}_s(\lambda) = \boldsymbol{\rho}$ by weight
$R^{r_s(\lambda)} C^{c_s(\lambda)} q^{|\lambda|}$, together with the generating function for the
empty remainder sequence (`rc.tex`).

## Main declarations

- **Partition counts and multivariate series**: `fin3Exp`, `mkMvSeries`, `subIccFinset`,
  `partCount`, `partSeries`, `emptyPartSeries`, `formalSum`, `coeffRC`, `liftQ`,
  `invQPochhammerRQ`, `invQPochhammerCQ`.
- **Empty remainder sequence**: `cqSeries`, `zeroTerm`, `qPochhammer_mul_zeroTerm`,
  `partCount_nil`, `coeffRC_emptyPartSeries`, `emptyPartSeries_eq_one_add_formalSum`,
  `emptyPartSeries_eq_one_add_sum`.

## Source correspondence

- `Lemma \ref{zero}` (`rc.tex:634-659`): `zeroTerm`, `qPochhammer_mul_zeroTerm`, `partCount_nil`,
  `coeffRC_emptyPartSeries`, `emptyPartSeries_eq_one_add_formalSum`,
  `emptyPartSeries_eq_one_add_sum`.
-/

public section

namespace Papers.arxiv_2407_16043

open QAnalogue

/-! ### Multivariate Power Series Infrastructure -/

/-- Multi-index `(n, r, c) : Fin 3 →₀ ℕ` representing the monomial $q^n R^r C^c$. -/
noncomputable def fin3Exp (n r c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 n + Finsupp.single 1 r + Finsupp.single 2 c

/-- Explicit unfolding of `fin3Exp`. -/
lemma fin3Exp_def (n r c : ℕ) :
    fin3Exp n r c = Finsupp.single 0 n + Finsupp.single 1 r + Finsupp.single 2 c := by rfl

@[simp, grind =] lemma fin3Exp_apply_zero (n r c : ℕ) : fin3Exp n r c 0 = n := by
  simp [fin3Exp_def]

@[simp, grind =] lemma fin3Exp_apply_one (n r c : ℕ) : fin3Exp n r c 1 = r := by
  simp [fin3Exp_def]

@[simp, grind =] lemma fin3Exp_apply_two (n r c : ℕ) : fin3Exp n r c 2 = c := by
  simp [fin3Exp_def]

/-- Every `e : Fin 3 →₀ ℕ` decomposes as `fin3Exp (e 0) (e 1) (e 2)`. -/
lemma eq_fin3Exp (e : Fin 3 →₀ ℕ) : e = fin3Exp (e 0) (e 1) (e 2) := by
  refine Finsupp.ext fun ⟨i, hi⟩ ↦ ?_
  match i, hi with | 0, _ | 1, _ | 2, _ => simp

@[simp, grind =] lemma fin3Exp_zero : fin3Exp 0 0 0 = 0 := by
  refine Finsupp.ext fun ⟨i, hi⟩ ↦ ?_
  match i, hi with | 0, _ | 1, _ | 2, _ => simp

lemma fin3Exp_add (n₁ r₁ c₁ n₂ r₂ c₂ : ℕ) :
    fin3Exp n₁ r₁ c₁ + fin3Exp n₂ r₂ c₂ = fin3Exp (n₁ + n₂) (r₁ + r₂) (c₁ + c₂) := by
  refine Finsupp.ext fun ⟨i, hi⟩ ↦ ?_
  match i, hi with | 0, _ | 1, _ | 2, _ => simp

@[simp] lemma fin3Exp_inj {n₁ r₁ c₁ n₂ r₂ c₂ : ℕ} :
    fin3Exp n₁ r₁ c₁ = fin3Exp n₂ r₂ c₂ ↔ n₁ = n₂ ∧ r₁ = r₂ ∧ c₁ = c₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg (· 0) h, by simpa using congrArg (· 1) h,
    by simpa using congrArg (· 2) h⟩, fun ⟨h1, h2, h3⟩ ↦ by subst h1 h2 h3; rfl⟩

/-- Construct a multivariate power series in `MvPowerSeries σ A` from its coefficient function. -/
@[expose] def mkMvSeries {σ A : Type*} (f : (σ →₀ ℕ) → A) : MvPowerSeries σ A := f

@[simp, grind =] lemma coeff_mkMvSeries {σ A : Type*} [Semiring A] (f : (σ →₀ ℕ) → A)
    (e : σ →₀ ℕ) : MvPowerSeries.coeff e (mkMvSeries f) = f e := rfl

/-- Finite subtype interval `{x : ℕ // a ≤ x}` truncated above at `b`. -/
def subIccFinset (a b : ℕ) : Finset {x : ℕ // a ≤ x} :=
  (Finset.Icc a b).subtype fun x ↦ a ≤ x

@[simp] lemma mem_subIccFinset_iff {a b : ℕ} {x : {x : ℕ // a ≤ x}} :
    x ∈ subIccFinset a b ↔ x.1 ≤ b := by
  rw [subIccFinset, Finset.mem_subtype, Finset.mem_Icc]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨x.2, h⟩⟩

lemma sum_subIccFinset {M : Type*} [AddCommMonoid M] (a b : ℕ) (f : {x : ℕ // a ≤ x} → M) :
    ∑ x ∈ subIccFinset a b, f x =
      ∑ k ∈ Finset.Icc a b, if h : a ≤ k then f ⟨k, h⟩ else 0 := by
  let g : ℕ → M := fun k ↦ if h : a ≤ k then f ⟨k, h⟩ else 0
  have hfg : ∀ x ∈ subIccFinset a b, f x = g x.1 := fun ⟨_, hk⟩ _ ↦ by
    dsimp only [g]; rw [dite_eq_left hk]
  rw [Finset.sum_congr rfl hfg, subIccFinset]
  exact Finset.sum_subtype_of_mem g fun x hx ↦ (Finset.mem_Icc.mp hx).1

/-- Number of partitions $\lambda \vdash n$ with $\boldsymbol{\rho}_s(\lambda) = \mathrm{rem}$,
$r_s(\lambda) = r$, and $c_s(\lambda) = c$. -/
def partCount (s : ℕ) (rem : List ℕ) (n r c : ℕ) : ℕ :=
  ((Finset.univ : Finset (Nat.Partition n)).filter
    fun lam ↦ remSeq s lam = rem ∧ partDivCount s lam = r ∧ sCellCount s lam = c).card

/-- Explicit unfolding of `partCount`. -/
theorem partCount_def (s : ℕ) (rem : List ℕ) (n r c : ℕ) :
    partCount s rem n r c =
      ((Finset.univ : Finset (Nat.Partition n)).filter
        fun lam ↦ remSeq s lam = rem ∧ partDivCount s lam = r ∧ sCellCount s lam = c).card := by
  rfl

/-- Multivariate generating series in `MvPowerSeries (Fin 3) A` for partitions with remainder
sequence `rem` weighted by $q^{|\lambda|} R^{r_s(\lambda)} C^{c_s(\lambda)}$. -/
def partSeries (s : ℕ) (rem : List ℕ) (A : Type*) [Semiring A] : MvPowerSeries (Fin 3) A :=
  mkMvSeries fun e : Fin 3 →₀ ℕ ↦ (partCount s rem (e 0) (e 1) (e 2) : A)

/-- Explicit unfolding of `partSeries`. -/
lemma partSeries_def (s : ℕ) (rem : List ℕ) (A : Type*) [Semiring A] :
    partSeries s rem A =
      mkMvSeries fun e : Fin 3 →₀ ℕ ↦ (partCount s rem (e 0) (e 1) (e 2) : A) := by rfl

@[simp, grind =] lemma coeff_partSeries (s : ℕ) (rem : List ℕ) (A : Type*) [Semiring A]
    (e : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff e (partSeries s rem A) = (partCount s rem (e 0) (e 1) (e 2) : A) := by
  rw [partSeries_def, coeff_mkMvSeries]

/-- Generating series of partitions with empty remainder sequence. -/
def emptyPartSeries (s : ℕ) (A : Type*) [Semiring A] : MvPowerSeries (Fin 3) A :=
  partSeries s [] A

/-- Explicit unfolding of `emptyPartSeries`. -/
lemma emptyPartSeries_def (s : ℕ) (A : Type*) [Semiring A] :
    emptyPartSeries s A = partSeries s [] A := by rfl

@[simp, grind =] lemma coeff_emptyPartSeries (s : ℕ) (A : Type*) [Semiring A] (e : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff e (emptyPartSeries s A) = (partCount s [] (e 0) (e 1) (e 2) : A) := by
  rw [emptyPartSeries_def, coeff_partSeries]

/-- Coefficient-wise formal sum of a locally finite family of multivariate power series. -/
noncomputable def formalSum {σ ι A : Type*} [Semiring A] (F : ι → MvPowerSeries σ A) :
    MvPowerSeries σ A :=
  mkMvSeries fun e ↦ ∑ᶠ i, MvPowerSeries.coeff e (F i)

/-- Explicit unfolding of `formalSum`. -/
lemma formalSum_def {σ ι A : Type*} [Semiring A] (F : ι → MvPowerSeries σ A) :
    formalSum F = mkMvSeries fun e ↦ ∑ᶠ i, MvPowerSeries.coeff e (F i) := by rfl

@[simp, grind =] lemma coeff_formalSum {σ ι A : Type*} [Semiring A] (F : ι → MvPowerSeries σ A)
    (e : σ →₀ ℕ) :
    MvPowerSeries.coeff e (formalSum F) = ∑ᶠ i, MvPowerSeries.coeff e (F i) := by
  rw [formalSum_def, coeff_mkMvSeries]

/-- Finite-set reduction of `coeff e (formalSum F)` when all nonzero terms at `e` lie in `S`. -/
lemma coeff_formalSum_eq_sum {σ ι A : Type*} [Semiring A] (F : ι → MvPowerSeries σ A)
    (e : σ →₀ ℕ) (S : Finset ι) (hS : ∀ i, i ∉ S → MvPowerSeries.coeff e (F i) = 0) :
    MvPowerSeries.coeff e (formalSum F) = ∑ i ∈ S, MvPowerSeries.coeff e (F i) := by
  rw [coeff_formalSum]
  exact finsum_eq_sum_of_support_subset _ fun i hi ↦ by_contra fun hni ↦ hi (hS i hni)

/-- Univariate $q$-series (`PowerSeries A`) extracted as the $[R^r C^c]$-coefficient of
`F : MvPowerSeries (Fin 3) A`. -/
noncomputable def coeffRC (r c : ℕ) {A : Type*} [Semiring A] (F : MvPowerSeries (Fin 3) A) :
    PowerSeries A :=
  PowerSeries.mk fun n ↦ MvPowerSeries.coeff (fin3Exp n r c) F

/-- Explicit unfolding of `coeffRC`. -/
lemma coeffRC_def (r c : ℕ) {A : Type*} [Semiring A] (F : MvPowerSeries (Fin 3) A) :
    coeffRC r c F = PowerSeries.mk fun n ↦ MvPowerSeries.coeff (fin3Exp n r c) F := by rfl

@[simp, grind =] lemma coeff_coeffRC (r c n : ℕ) {A : Type*} [Semiring A]
    (F : MvPowerSeries (Fin 3) A) :
    PowerSeries.coeff n (coeffRC r c F) = MvPowerSeries.coeff (fin3Exp n r c) F := by
  simp [coeffRC_def]

/-- Two series in `MvPowerSeries (Fin 3) A` are equal iff all their `coeffRC r c` slices agree. -/
theorem ext_coeffRC {A : Type*} [Semiring A] {F G : MvPowerSeries (Fin 3) A}
    (h : ∀ r c : ℕ, coeffRC r c F = coeffRC r c G) : F = G := by
  ext e
  have he := congrArg (PowerSeries.coeff (e 0)) (h (e 1) (e 2))
  simp only [coeff_coeffRC, ← eq_fin3Exp e] at he; exact he

@[simp] lemma coeffRC_zero (r c : ℕ) (A : Type*) [Semiring A] :
    coeffRC r c (0 : MvPowerSeries (Fin 3) A) = 0 := by ext n; simp

@[simp] lemma coeffRC_add (r c : ℕ) {A : Type*} [Semiring A]
    (F G : MvPowerSeries (Fin 3) A) :
    coeffRC r c (F + G) = coeffRC r c F + coeffRC r c G := by ext n; simp

lemma coeffRC_sub (r c : ℕ) {A : Type*} [Ring A] (F G : MvPowerSeries (Fin 3) A) :
    coeffRC r c (F - G) = coeffRC r c F - coeffRC r c G := by ext n; simp

@[simp] lemma coeffRC_sum {ι A : Type*} [Semiring A] (r c : ℕ) (S : Finset ι)
    (F : ι → MvPowerSeries (Fin 3) A) :
    coeffRC r c (∑ i ∈ S, F i) = ∑ i ∈ S, coeffRC r c (F i) := by ext n; simp

@[simp] lemma coeffRC_one (r c : ℕ) (A : Type*) [Semiring A] :
    coeffRC r c (1 : MvPowerSeries (Fin 3) A) = if r = 0 ∧ c = 0 then 1 else 0 := by
  ext n; rw [coeff_coeffRC, MvPowerSeries.coeff_one]
  by_cases hrc : r = 0 ∧ c = 0
  · rcases hrc with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, PowerSeries.coeff_one]
    by_cases hn : n = 0
    · subst hn; simp
    · simp [show fin3Exp n 0 0 ≠ 0 from fun h ↦ hn (by simpa using congrArg (· 0) h), hn]
  · simp only [hrc, ↓reduceIte, map_zero]
    exact ite_eq_right fun h ↦ hrc ⟨by simpa using congrArg (· 1) h,
      by simpa using congrArg (· 2) h⟩

/-- Finite-set reduction for `coeffRC r c (formalSum F)`. -/
lemma coeffRC_formalSum_eq_sum {ι A : Type*} [Semiring A] (r c : ℕ)
    (F : ι → MvPowerSeries (Fin 3) A) (S : Finset ι)
    (hS : ∀ i, i ∉ S → coeffRC r c (F i) = 0) :
    coeffRC r c (formalSum F) = ∑ i ∈ S, coeffRC r c (F i) := by
  ext n; rw [coeff_coeffRC, coeff_formalSum_eq_sum F (fin3Exp n r c) S, map_sum]
  · simp only [coeff_coeffRC]
  · intro i hi; simpa [coeff_coeffRC] using congrArg (PowerSeries.coeff n) (hS i hi)

lemma coeff_X_pow_mul {σ A : Type*} [Semiring A] (i : σ) (d : ℕ)
    (F : MvPowerSeries σ A) (e : σ →₀ ℕ) :
    MvPowerSeries.coeff e (MvPowerSeries.X i ^ d * F) =
      if d ≤ e i then MvPowerSeries.coeff (e - Finsupp.single i d) F else 0 := by
  classical
  rw [MvPowerSeries.coeff_mul]
  split_ifs with hle
  · have hdecomp : Finsupp.single i d + (e - Finsupp.single i d) = e := by
      refine Finsupp.ext fun j ↦ ?_
      by_cases hj : i = j
      · subst hj; simp [Nat.add_sub_of_le hle]
      · rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm hj), zero_add,
          Nat.sub_zero]
    rw [Finset.sum_eq_single (Finsupp.single i d, e - Finsupp.single i d)]
    · rw [MvPowerSeries.coeff_X_pow, ite_eq_left rfl, one_mul]
    · rintro ⟨p₁, p₂⟩ hp hne; rw [MvPowerSeries.coeff_X_pow]
      split_ifs with hp₁
      · exfalso; apply hne; ext1
        · exact hp₁
        · have hsum := Finset.mem_antidiagonal.mp hp
          rw [hp₁] at hsum; exact add_left_cancel (hsum.trans hdecomp.symm)
      · simp
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr hdecomp) hnot
  · refine Finset.sum_eq_zero fun ⟨p₁, p₂⟩ hp ↦ ?_
    have hsum := congrArg (· i) (Finset.mem_antidiagonal.mp hp)
    simp only [Finsupp.add_apply] at hsum
    have hne : p₁ ≠ Finsupp.single i d := fun h ↦ by
      rw [h, Finsupp.single_eq_same] at hsum; omega
    rw [MvPowerSeries.coeff_X_pow, ite_eq_right hne, zero_mul]

/-- Multiplication by `(MvPowerSeries.X i) ^ d` on the left is injective over any semiring `A`. -/
theorem X_pow_mul_injective {σ A : Type*} [Semiring A] (i : σ) (d : ℕ) :
    Function.Injective (fun F : MvPowerSeries σ A ↦ MvPowerSeries.X i ^ d * F) := by
  classical
  intro F G h; ext e
  have he := congrArg (MvPowerSeries.coeff (e + Finsupp.single i d)) h
  have hle : d ≤ (e + Finsupp.single i d) i := by simp
  have hsub : e + Finsupp.single i d - Finsupp.single i d = e := by
    refine Finsupp.ext fun j ↦ ?_
    by_cases hj : i = j
    · subst hj; simp
    · rw [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hj), add_zero,
        Nat.sub_zero]
  simpa only [coeff_X_pow_mul, hle, ↓reduceIte, hsub] using he

/-- Shift formula for `coeffRC` under left multiplication by `(MvPowerSeries.X 1) ^ d` ($R^d$). -/
lemma coeffRC_X_one_pow_mul (r c d : ℕ) {A : Type*} [Semiring A] (F : MvPowerSeries (Fin 3) A) :
    coeffRC r c (MvPowerSeries.X 1 ^ d * F) =
      if d ≤ r then coeffRC (r - d) c F else 0 := by
  ext n; rw [coeff_coeffRC, coeff_X_pow_mul, fin3Exp_apply_one]
  split_ifs with hle
  · rw [coeff_coeffRC]; congr 2
    refine Finsupp.ext fun ⟨i, hi⟩ ↦ ?_
    match i, hi with | 0, _ | 1, _ | 2, _ => simp
  · simp

/-- Shift formula for `coeffRC` under left multiplication by `(MvPowerSeries.X 2) ^ d` ($C^d$). -/
lemma coeffRC_X_two_pow_mul (r c d : ℕ) {A : Type*} [Semiring A] (F : MvPowerSeries (Fin 3) A) :
    coeffRC r c (MvPowerSeries.X 2 ^ d * F) =
      if d ≤ c then coeffRC r (c - d) F else 0 := by
  ext n; rw [coeff_coeffRC, coeff_X_pow_mul, fin3Exp_apply_two]
  split_ifs with hle
  · rw [coeff_coeffRC]; congr 2
    refine Finsupp.ext fun ⟨i, hi⟩ ↦ ?_
    match i, hi with | 0, _ | 1, _ | 2, _ => simp
  · simp

@[simp] lemma coeffRC_X_one_pow (r c d : ℕ) (A : Type*) [Semiring A] :
    coeffRC r c ((MvPowerSeries.X 1 : MvPowerSeries (Fin 3) A) ^ d) =
      if r = d ∧ c = 0 then 1 else 0 := by
  have h := coeffRC_X_one_pow_mul r c d (1 : MvPowerSeries (Fin 3) A)
  rw [mul_one, coeffRC_one] at h; rw [h]
  split_ifs <;> simp_all; omega

@[simp] lemma coeffRC_X_two_pow (r c d : ℕ) (A : Type*) [Semiring A] :
    coeffRC r c ((MvPowerSeries.X 2 : MvPowerSeries (Fin 3) A) ^ d) =
      if r = 0 ∧ c = d then 1 else 0 := by
  have h := coeffRC_X_two_pow_mul r c d (1 : MvPowerSeries (Fin 3) A)
  rw [mul_one, coeffRC_one] at h; rw [h]
  split_ifs <;> simp_all; omega

/-- Ring homomorphism embedding `PowerSeries A` into `MvPowerSeries (Fin 3) A` in variable `0`. -/
noncomputable def liftQ {A : Type*} [Semiring A] : PowerSeries A →+* MvPowerSeries (Fin 3) A where
  toFun f := mkMvSeries fun e ↦ if e 1 = 0 ∧ e 2 = 0 then PowerSeries.coeff (e 0) f else 0
  map_one' := by
    ext e; rw [coeff_mkMvSeries, PowerSeries.coeff_one, MvPowerSeries.coeff_one]
    by_cases h12 : e 1 = 0 ∧ e 2 = 0
    · rw [ite_eq_left h12]
      by_cases h0 : e 0 = 0
      · have he0 : e = 0 := by rw [eq_fin3Exp e, h0, h12.1, h12.2, fin3Exp_zero]
        rw [ite_eq_left h0, ite_eq_left he0]
      · have he0 : e ≠ 0 := fun h ↦ h0 (by simp [h])
        rw [ite_eq_right h0, ite_eq_right he0]
    · have he0 : e ≠ 0 := fun h ↦ h12 ⟨by simp [h], by simp [h]⟩
      rw [ite_eq_right h12, ite_eq_right he0]
  map_mul' f g := by
    ext e; rw [coeff_mkMvSeries, MvPowerSeries.coeff_mul, PowerSeries.coeff_mul]
    by_cases h12 : e 1 = 0 ∧ e 2 = 0
    · rw [ite_eq_left h12]; simp only [coeff_mkMvSeries]
      have hfilt : ∑ q ∈ Finset.antidiagonal e,
          (if q.1 1 = 0 ∧ q.1 2 = 0 then PowerSeries.coeff (q.1 0) f else 0) *
            (if q.2 1 = 0 ∧ q.2 2 = 0 then PowerSeries.coeff (q.2 0) g else 0) =
          ∑ q ∈ (Finset.antidiagonal e).filter (fun q ↦ q.1 1 = 0 ∧ q.1 2 = 0),
            PowerSeries.coeff (q.1 0) f * PowerSeries.coeff (q.2 0) g := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hsum := Finset.mem_antidiagonal.mp hq
        have h1 : q.1 1 + q.2 1 = 0 := by simpa [h12.1] using congrArg (· 1) hsum
        have h2 : q.1 2 + q.2 2 = 0 := by simpa [h12.2] using congrArg (· 2) hsum
        split_ifs <;> simp_all
      rw [hfilt]; symm
      refine Finset.sum_bij (fun q _ ↦ (q.1 0, q.2 0))
        (fun q hq ↦ Finset.mem_antidiagonal.mpr (by
          simpa using congrArg (· 0) (Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hq).1)))
        (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_)
        (fun p hp ↦ ⟨(fin3Exp p.1 0 0, fin3Exp p.2 0 0), Finset.mem_filter.mpr ⟨by
          rw [Finset.mem_antidiagonal, fin3Exp_add, Finset.mem_antidiagonal.mp hp]
          simp only [add_zero]
          conv_rhs => rw [eq_fin3Exp e, h12.1, h12.2], by simp⟩, by simp⟩)
        (fun _ _ ↦ rfl)
      rcases Finset.mem_filter.mp hq₁ with ⟨ha₁, hq1₁⟩
      rcases Finset.mem_filter.mp hq₂ with ⟨ha₂, hq1₂⟩
      have hs₁ := Finset.mem_antidiagonal.mp ha₁; have hs₂ := Finset.mem_antidiagonal.mp ha₂
      have hp0 := Prod.ext_iff.mp heq; dsimp only at hp0
      have hq1_eq : q₁.1 = q₂.1 := by
        rw [eq_fin3Exp q₁.1, eq_fin3Exp q₂.1, hp0.1, hq1₁.1, hq1₁.2, hq1₂.1, hq1₂.2]
      have hq2_eq : q₁.2 = q₂.2 := by
        have h21 : q₁.2 1 = q₂.2 1 := by
          simpa [hq1₁.1, hq1₂.1] using congrArg (· 1) (hs₁.trans hs₂.symm)
        have h22 : q₁.2 2 = q₂.2 2 := by
          simpa [hq1₁.2, hq1₂.2] using congrArg (· 2) (hs₁.trans hs₂.symm)
        rw [eq_fin3Exp q₁.2, eq_fin3Exp q₂.2, hp0.2, h21, h22]
      exact Prod.ext hq1_eq hq2_eq
    · rw [ite_eq_right h12]; simp only [coeff_mkMvSeries]; symm
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hsum := Finset.mem_antidiagonal.mp hq
      have h1 : q.1 1 + q.2 1 = e 1 := congrArg (· 1) hsum
      have h2 : q.1 2 + q.2 2 = e 2 := congrArg (· 2) hsum
      split_ifs with hq1 hq2
      · exfalso; exact h12 ⟨by omega, by omega⟩
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _
  map_zero' := by ext e; rw [coeff_mkMvSeries, map_zero, map_zero, ite_self]
  map_add' f g := by
    ext e; rw [coeff_mkMvSeries, map_add, map_add, coeff_mkMvSeries, coeff_mkMvSeries]
    split_ifs <;> simp

@[simp] lemma liftQ_X {A : Type*} [Semiring A] :
    liftQ (PowerSeries.X : PowerSeries A) = MvPowerSeries.X 0 := by
  ext e; change (if e 1 = 0 ∧ e 2 = 0 then PowerSeries.coeff (e 0) PowerSeries.X else 0) = _
  rw [PowerSeries.coeff_X, MvPowerSeries.coeff_X]
  by_cases he : e = Finsupp.single 0 1
  · subst he; simp
  · rw [ite_eq_right he]; split_ifs with h12 h0
    · exfalso; apply he; rw [eq_fin3Exp e, h0, h12.1, h12.2, fin3Exp_def]; simp
    · rfl
    · rfl

/-- `coeffRC r c` commutes with left multiplication by `liftQ f`. -/
@[simp] lemma coeffRC_liftQ_mul (r c : ℕ) {A : Type*} [Semiring A] (f : PowerSeries A)
    (G : MvPowerSeries (Fin 3) A) :
    coeffRC r c (liftQ f * G) = f * coeffRC r c G := by
  ext n; rw [coeff_coeffRC, MvPowerSeries.coeff_mul, PowerSeries.coeff_mul]
  have hfilt : ∑ q ∈ Finset.antidiagonal (fin3Exp n r c),
      MvPowerSeries.coeff q.1 (liftQ f) * MvPowerSeries.coeff q.2 G =
      ∑ q ∈ (Finset.antidiagonal (fin3Exp n r c)).filter (fun q ↦ q.1 1 = 0 ∧ q.1 2 = 0),
        PowerSeries.coeff (q.1 0) f * MvPowerSeries.coeff q.2 G := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    change (if q.1 1 = 0 ∧ q.1 2 = 0 then PowerSeries.coeff (q.1 0) f else 0) * _ = _
    split_ifs <;> simp
  rw [hfilt]; symm
  refine Finset.sum_bij (fun p _ ↦ (fin3Exp p.1 0 0, fin3Exp p.2 r c))
    (fun p hp ↦ Finset.mem_filter.mpr ⟨by
      rw [Finset.mem_antidiagonal, fin3Exp_add, Finset.mem_antidiagonal.mp hp, zero_add,
        zero_add], by simp⟩)
    (fun p₁ _ p₂ _ hp ↦ Prod.ext (fin3Exp_inj.mp (congrArg Prod.fst hp)).1
      (fin3Exp_inj.mp (congrArg Prod.snd hp)).1)
    (fun q hq ↦ ?_) (fun p _ ↦ by simp)
  rcases Finset.mem_filter.mp hq with ⟨hanti, hq1⟩
  have hsum := Finset.mem_antidiagonal.mp hanti
  have hr : q.2 1 = r := by simpa [hq1.1] using congrArg (· 1) hsum
  have hc : q.2 2 = c := by simpa [hq1.2] using congrArg (· 2) hsum
  exact ⟨(q.1 0, q.2 0), Finset.mem_antidiagonal.mpr (by simpa using congrArg (· 0) hsum),
    Prod.ext (by conv_rhs => rw [eq_fin3Exp q.1, hq1.1, hq1.2])
      (by conv_rhs => rw [eq_fin3Exp q.2, hr, hc])⟩

/-- Left multiplication by `(MvPowerSeries.X 0) ^ d` ($q^d$) shifts `coeffRC` by `X ^ d`. -/
lemma coeffRC_X_zero_pow_mul (r c d : ℕ) {A : Type*} [Semiring A]
    (G : MvPowerSeries (Fin 3) A) :
    coeffRC r c (MvPowerSeries.X 0 ^ d * G) = PowerSeries.X ^ d * coeffRC r c G := by
  rw [← liftQ_X, ← map_pow, coeffRC_liftQ_mul]

/-- Formal inverse of $(R Q; Q)_k$ in `MvPowerSeries (Fin 3) A`, expanding as
$\sum_{l \ge 0} \binom{l + k - 1}{l}_Q (R Q)^l$. -/
noncomputable def invQPochhammerRQ (s k : ℕ) (A : Type*) [Semiring A] :
    MvPowerSeries (Fin 3) A :=
  let Q : MvPowerSeries (Fin 3) A := MvPowerSeries.X 0 ^ s
  formalSum fun l : ℕ ↦ qBinom Q (l + k - 1) l * (MvPowerSeries.X 1 * Q) ^ l

/-- Explicit unfolding of `invQPochhammerRQ`. -/
lemma invQPochhammerRQ_def (s k : ℕ) (A : Type*) [Semiring A] :
    invQPochhammerRQ s k A =
      formalSum fun l : ℕ ↦
        qBinom (MvPowerSeries.X 0 ^ s) (l + k - 1) l *
          (MvPowerSeries.X 1 * MvPowerSeries.X 0 ^ s) ^ l := by rfl

/-- Formal inverse of $(C Q; Q)_k$ in `MvPowerSeries (Fin 3) A`, expanding as
$\sum_{l \ge 0} \binom{l + k - 1}{l}_Q (C Q)^l$. -/
noncomputable def invQPochhammerCQ (s k : ℕ) (A : Type*) [Semiring A] :
    MvPowerSeries (Fin 3) A :=
  let Q : MvPowerSeries (Fin 3) A := MvPowerSeries.X 0 ^ s
  formalSum fun l : ℕ ↦ qBinom Q (l + k - 1) l * (MvPowerSeries.X 2 * Q) ^ l

/-- Explicit unfolding of `invQPochhammerCQ`. -/
lemma invQPochhammerCQ_def (s k : ℕ) (A : Type*) [Semiring A] :
    invQPochhammerCQ s k A =
      formalSum fun l : ℕ ↦
        qBinom (MvPowerSeries.X 0 ^ s) (l + k - 1) l *
          (MvPowerSeries.X 2 * MvPowerSeries.X 0 ^ s) ^ l := by rfl

lemma liftQ_qBinom_pow (s n k : ℕ) {A : Type*} [CommSemiring A] :
    liftQ (qBinom ((PowerSeries.X : PowerSeries A) ^ s) n k) =
      qBinom ((MvPowerSeries.X 0 : MvPowerSeries (Fin 3) A) ^ s) n k := by
  rw [map_qBinom, map_pow, liftQ_X]

@[simp] lemma coeffRC_invQPochhammerRQ (s k r c : ℕ) (A : Type*) [CommSemiring A] :
    coeffRC r c (invQPochhammerRQ s k A) =
      if c = 0 then
        qBinom ((PowerSeries.X : PowerSeries A) ^ s) (r + k - 1) r *
          ((PowerSeries.X : PowerSeries A) ^ s) ^ r
      else 0 := by
  rw [invQPochhammerRQ_def]
  have hterm (l : ℕ) :
      coeffRC r c (qBinom ((MvPowerSeries.X 0 : MvPowerSeries (Fin 3) A) ^ s) (l + k - 1) l *
          (MvPowerSeries.X 1 * MvPowerSeries.X 0 ^ s) ^ l) =
        if r = l ∧ c = 0 then
          qBinom ((PowerSeries.X : PowerSeries A) ^ s) (l + k - 1) l *
            ((PowerSeries.X : PowerSeries A) ^ s) ^ l
        else 0 := by
    have hmul : qBinom ((MvPowerSeries.X 0 : MvPowerSeries (Fin 3) A) ^ s) (l + k - 1) l *
        (MvPowerSeries.X 1 * MvPowerSeries.X 0 ^ s) ^ l =
        liftQ (qBinom ((PowerSeries.X : PowerSeries A) ^ s) (l + k - 1) l *
          ((PowerSeries.X : PowerSeries A) ^ s) ^ l) * MvPowerSeries.X 1 ^ l := by
      rw [map_mul, liftQ_qBinom_pow, map_pow, map_pow, liftQ_X]; ring
    rw [hmul, coeffRC_liftQ_mul, coeffRC_X_one_pow, mul_ite, mul_one, mul_zero]
  rw [coeffRC_formalSum_eq_sum r c _ {r}]
  · simp only [Finset.sum_singleton, hterm r, true_and]
  · intro l hl; rw [Finset.mem_singleton] at hl
    rw [hterm l]; exact ite_eq_right fun h ↦ hl h.1.symm

@[simp] lemma coeffRC_invQPochhammerCQ (s k r c : ℕ) (A : Type*) [CommSemiring A] :
    coeffRC r c (invQPochhammerCQ s k A) =
      if r = 0 then
        qBinom ((PowerSeries.X : PowerSeries A) ^ s) (c + k - 1) c *
          ((PowerSeries.X : PowerSeries A) ^ s) ^ c
      else 0 := by
  rw [invQPochhammerCQ_def]
  have hterm (l : ℕ) :
      coeffRC r c (qBinom ((MvPowerSeries.X 0 : MvPowerSeries (Fin 3) A) ^ s) (l + k - 1) l *
          (MvPowerSeries.X 2 * MvPowerSeries.X 0 ^ s) ^ l) =
        if r = 0 ∧ c = l then
          qBinom ((PowerSeries.X : PowerSeries A) ^ s) (l + k - 1) l *
            ((PowerSeries.X : PowerSeries A) ^ s) ^ l
        else 0 := by
    have hmul : qBinom ((MvPowerSeries.X 0 : MvPowerSeries (Fin 3) A) ^ s) (l + k - 1) l *
        (MvPowerSeries.X 2 * MvPowerSeries.X 0 ^ s) ^ l =
        liftQ (qBinom ((PowerSeries.X : PowerSeries A) ^ s) (l + k - 1) l *
          ((PowerSeries.X : PowerSeries A) ^ s) ^ l) * MvPowerSeries.X 2 ^ l := by
      rw [map_mul, liftQ_qBinom_pow, map_pow, map_pow, liftQ_X]; ring
    rw [hmul, coeffRC_liftQ_mul, coeffRC_X_two_pow, mul_ite, mul_one, mul_zero]
  rw [coeffRC_formalSum_eq_sum r c _ {c}]
  · simp only [Finset.sum_singleton, hterm c, and_true]
  · intro l hl; rw [Finset.mem_singleton] at hl
    rw [hterm l]; exact ite_eq_right fun h ↦ hl h.2.symm

/-- Formal inverse identity $(C Q; Q)_k \cdot \mathrm{invQPochhammerCQ}(s, k, A) = 1$. -/
theorem qPochhammer_mul_invQPochhammerCQ (s k : ℕ) (A : Type*) [CommRing A] :
    let Q : MvPowerSeries (Fin 3) A := MvPowerSeries.X 0 ^ s
    qPochhammer (MvPowerSeries.X 2 * Q) Q k * invQPochhammerCQ s k A = 1 := by
  intro Q; induction k with
  | zero =>
    rw [qPochhammer_zero, one_mul]; refine ext_coeffRC fun r c ↦ ?_
    rw [coeffRC_invQPochhammerCQ, coeffRC_one]; rcases c with _ | c <;> simp
  | succ k ih =>
    have hstep : (1 - MvPowerSeries.X 2 * Q * Q ^ k) * invQPochhammerCQ s (k + 1) A =
        invQPochhammerCQ s k A := by
      refine ext_coeffRC fun r c ↦ ?_
      have hrew : MvPowerSeries.X 2 * Q * Q ^ k * invQPochhammerCQ s (k + 1) A =
          MvPowerSeries.X 2 ^ 1 *
            (liftQ (((PowerSeries.X : PowerSeries A) ^ s) ^ (k + 1)) *
              invQPochhammerCQ s (k + 1) A) := by
        rw [map_pow, map_pow, liftQ_X]; dsimp only [Q]; ring
      rw [sub_mul, one_mul, coeffRC_sub, hrew, coeffRC_X_two_pow_mul,
        coeffRC_invQPochhammerCQ, coeffRC_invQPochhammerCQ]
      by_cases hr : r = 0
      · subst hr; simp only [↓reduceIte, coeffRC_liftQ_mul, coeffRC_invQPochhammerCQ]
        cases c with
        | zero => simp
        | succ n =>
          simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
          cases k with
          | zero => simp; ring
          | succ k' =>
            rw [show n + 1 + (k' + 1 + 1) - 1 = (n + (k' + 1)) + 1 by omega,
              show n + (k' + 1 + 1) - 1 = n + (k' + 1) by omega,
              show n + 1 + (k' + 1) - 1 = n + (k' + 1) by omega,
              qBinom_succ_succ' _ (n + (k' + 1)) n, Nat.add_sub_cancel_left]; ring
      · rw [ite_eq_right hr, ite_eq_right hr]
        split_ifs
        · rw [coeffRC_liftQ_mul, coeffRC_invQPochhammerCQ, ite_eq_right hr, mul_zero, sub_zero]
        · exact sub_zero _
    rw [qPochhammer_succ_right, mul_assoc, hstep, ih]

/-! ### Empty Remainder Sequence (`Lemma \ref{zero}`) -/

/-- The series $\frac{C Q^k}{(C Q; Q)_k}$ in `MvPowerSeries (Fin 3) A`. -/
noncomputable def cqSeries (s k : ℕ) (A : Type*) [Semiring A] : MvPowerSeries (Fin 3) A :=
  MvPowerSeries.X 2 * (MvPowerSeries.X 0 ^ s) ^ k * invQPochhammerCQ s k A

/-- Explicit unfolding of `cqSeries`. -/
lemma cqSeries_def (s k : ℕ) (A : Type*) [Semiring A] :
    cqSeries s k A = MvPowerSeries.X 2 * (MvPowerSeries.X 0 ^ s) ^ k * invQPochhammerCQ s k A := by
  rfl

/-- Denominator-cleared equation $(C Q; Q)_k \cdot \mathrm{cqSeries}(s, k, A) = C Q^k$. -/
theorem qPochhammer_mul_cqSeries (s k : ℕ) (A : Type*) [CommRing A] :
    let Q : MvPowerSeries (Fin 3) A := MvPowerSeries.X 0 ^ s
    qPochhammer (MvPowerSeries.X 2 * Q) Q k * cqSeries s k A = MvPowerSeries.X 2 * Q ^ k := by
  intro Q
  rw [cqSeries_def,
    show qPochhammer (MvPowerSeries.X 2 * Q) Q k *
      (MvPowerSeries.X 2 * Q ^ k * invQPochhammerCQ s k A) =
      MvPowerSeries.X 2 * Q ^ k *
        (qPochhammer (MvPowerSeries.X 2 * Q) Q k * invQPochhammerCQ s k A) by ring,
    qPochhammer_mul_invQPochhammerCQ, mul_one]

/-- The $k$-row term $R^k \frac{C Q^k}{(C Q; Q)_k}$ in `Lemma \ref{zero}`. -/
noncomputable def zeroTerm (s k : ℕ) (A : Type*) [Semiring A] : MvPowerSeries (Fin 3) A :=
  MvPowerSeries.X 1 ^ k * cqSeries s k A

/-- Explicit unfolding of `zeroTerm`. -/
lemma zeroTerm_def (s k : ℕ) (A : Type*) [Semiring A] :
    zeroTerm s k A = MvPowerSeries.X 1 ^ k * cqSeries s k A := by rfl

/-- Denominator-cleared defining identity $(C Q; Q)_k \cdot \mathrm{zeroTerm}(s, k, A) =
R^k C Q^k$. -/
theorem qPochhammer_mul_zeroTerm (s k : ℕ) (A : Type*) [CommRing A] :
    let Q : MvPowerSeries (Fin 3) A := MvPowerSeries.X 0 ^ s
    qPochhammer (MvPowerSeries.X 2 * Q) Q k * zeroTerm s k A =
      MvPowerSeries.X 1 ^ k * MvPowerSeries.X 2 * Q ^ k := by
  intro Q
  rw [zeroTerm_def,
    show qPochhammer (MvPowerSeries.X 2 * Q) Q k * (MvPowerSeries.X 1 ^ k * cqSeries s k A) =
      MvPowerSeries.X 1 ^ k * (qPochhammer (MvPowerSeries.X 2 * Q) Q k * cqSeries s k A) by ring,
    qPochhammer_mul_cqSeries, mul_assoc]

/-- `[R^r C^c]`-slice of `cqSeries s k A`. -/
@[simp] lemma coeffRC_cqSeries (s k r c : ℕ) (A : Type*) [CommSemiring A] :
    coeffRC r c (cqSeries s k A) =
      if r = 0 ∧ 1 ≤ c then
        ((PowerSeries.X : PowerSeries A) ^ s) ^ (k + c - 1) *
          qBinom ((PowerSeries.X : PowerSeries A) ^ s) (c + k - 2) (c - 1)
      else 0 := by
  have hrew : MvPowerSeries.X 2 * (MvPowerSeries.X 0 ^ s) ^ k * invQPochhammerCQ s k A =
      MvPowerSeries.X 2 ^ 1 *
        (liftQ (((PowerSeries.X : PowerSeries A) ^ s) ^ k) * invQPochhammerCQ s k A) := by
    rw [map_pow, map_pow, liftQ_X]; ring
  rw [cqSeries_def, hrew, coeffRC_X_two_pow_mul]
  by_cases hc : 1 ≤ c
  · simp only [hc, ↓reduceIte, coeffRC_liftQ_mul, coeffRC_invQPochhammerCQ, and_true]
    by_cases hr : r = 0
    · simp only [hr, ↓reduceIte]
      rw [show c - 1 + k - 1 = c + k - 2 by omega, mul_comm (qBinom _ _ _), ← mul_assoc,
        ← pow_add, show k + (c - 1) = k + c - 1 by omega]
    · simp [hr]
  · simp [hc]

/-- `[R^r C^c]`-slice of `zeroTerm s k A`. -/
@[simp] lemma coeffRC_zeroTerm (s k r c : ℕ) (A : Type*) [CommSemiring A] :
    coeffRC r c (zeroTerm s k A) =
      if r = k ∧ 1 ≤ c then
        ((PowerSeries.X : PowerSeries A) ^ s) ^ (k + c - 1) *
          qBinom ((PowerSeries.X : PowerSeries A) ^ s) (c + k - 2) (c - 1)
      else 0 := by
  rw [zeroTerm_def, coeffRC_X_one_pow_mul]
  by_cases hk : k ≤ r
  · simp only [hk, ↓reduceIte, coeffRC_cqSeries]
    by_cases hrk : r = k
    · subst hrk; simp
    · have hne : r - k ≠ 0 := by omega
      simp [hrk, hne]
  · have hne : r ≠ k := by omega
    simp [hk, hne]

lemma coeff_X_pow_mul_eq_zero_of_lt {A : Type*} [Semiring A] {n m : ℕ} (h : n < m)
    (g : PowerSeries A) : PowerSeries.coeff n (PowerSeries.X ^ m * g) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hp1 : p.1 ≠ m := by have := Finset.mem_antidiagonal.mp hp; omega
  rw [PowerSeries.coeff_X_pow, ite_eq_right hp1, zero_mul]

/-- `coeff e (cqSeries s k A) = 0` whenever `e 0 < s * k`. -/
lemma coeff_cqSeries_eq_zero_of_lt {s k : ℕ} {A : Type*} [CommSemiring A] {e : Fin 3 →₀ ℕ}
    (hlt : e 0 < s * k) : MvPowerSeries.coeff e (cqSeries s k A) = 0 := by
  rw [eq_fin3Exp e, ← coeff_coeffRC, coeffRC_cqSeries]
  split_ifs with hrc
  · rw [← pow_mul]
    exact coeff_X_pow_mul_eq_zero_of_lt
      (lt_of_lt_of_le hlt (Nat.mul_le_mul_left s (by omega))) _
  · simp

/-- Vanishing of `coeff e (zeroTerm s k A)` off `e 1 = k`, `1 ≤ e 2`, and `s * k ≤ e 0`. -/
theorem coeff_zeroTerm_eq_zero_of {s k : ℕ} {A : Type*} [CommSemiring A] {e : Fin 3 →₀ ℕ}
    (h : e 1 ≠ k ∨ e 2 = 0 ∨ e 0 < s * k) :
    MvPowerSeries.coeff e (zeroTerm s k A) = 0 := by
  rcases h with h1 | h2 | h0
  · rw [eq_fin3Exp e, ← coeff_coeffRC, coeffRC_zeroTerm, ite_eq_right (by simp [h1]), map_zero]
  · rw [eq_fin3Exp e, ← coeff_coeffRC, coeffRC_zeroTerm, ite_eq_right (by omega), map_zero]
  · rw [zeroTerm_def, coeff_X_pow_mul]
    split_ifs
    · exact coeff_cqSeries_eq_zero_of_lt (by simpa using h0)
    · rfl

lemma sReduceYD_toPartition_sBlowUp {s n : ℕ} (hs : 0 < s) (D : YoungDiagram)
    (hcard : s * D.card = n) :
    let ν := (sBlowUpYD s D).toPartition (by rw [card_sBlowUpYD, hcard] : (sBlowUpYD s D).card = n)
    sReduceYD s ν = D ∧ remSeq s ν = [] := by
  intro ν
  have hof : YoungDiagram.ofPartition ν = sBlowUpYD s D := YoungDiagram.ofPartition_toPartition _
  have hsred : sReduceYD s ν = D := YoungDiagram.rowLen_injective (funext fun k ↦ by
    rw [rowLen_sReduceYD, hof, rowLen_sBlowUpYD, Nat.mul_div_cancel_left _ hs])
  exact ⟨hsred, (sBlowUpYD_sReduce_eq_iff s ν).mp (by rw [hsred, hof])⟩

/-- Exact combinatorial formula for `partCount s [] n r c` (`0 < s`). -/
theorem partCount_nil {s : ℕ} (hs : 0 < s) (n r c : ℕ) :
    partCount s [] n r c =
      if r = 0 then
        if n = 0 ∧ c = 0 then 1 else 0
      else if 1 ≤ c ∧ s ∣ n ∧ r + c - 1 ≤ n / s then
        (rectPartitions (r - 1) (c - 1) (n / s - (r + c - 1))).card
      else 0 := by
  rw [partCount_def]
  rcases r with _ | r'
  · simp only [↓reduceIte]
    by_cases hnc : n = 0 ∧ c = 0
    · rcases hnc with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]
      have huniq : ((Finset.univ : Finset (Nat.Partition 0)).filter
          fun lam ↦ remSeq s lam = [] ∧ partDivCount s lam = 0 ∧ sCellCount s lam = 0) =
          {default} := by
        ext lam; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun _ ↦ Subsingleton.elim _ _, fun _ ↦ ?_⟩
        have hcard0 : lam.parts.card = 0 := by simp [Subsingleton.elim lam default]
        have hrem0 : remSeq s lam = [] := by
          have := partDivCount_add_length_remSeq s lam; rw [← List.length_eq_zero_iff]; omega
        refine ⟨hrem0, by have := partDivCount_le_card_parts s lam; omega, ?_⟩
        rw [sCellCount_eq_sum_range hs lam, hcard0, Finset.sum_range_zero]
      rw [huniq, Finset.card_singleton]
    · rw [ite_eq_right hnc, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro lam - ⟨hrem, hr0, hc0⟩
      have hlen0 : lam.parts.card = 0 := by
        have := partDivCount_add_length_remSeq s lam; simp [hrem, hr0] at this; omega
      have hn0 : n = 0 := by
        have hnil : partsList lam = [] :=
          List.length_eq_zero_iff.mp ((length_partsList lam).trans hlen0)
        rw [← sum_partsList lam, hnil, List.sum_nil]
      exact hnc ⟨hn0, by rw [← hc0, sCellCount_eq_sum_range hs lam, hlen0, Finset.sum_range_zero]⟩
  · simp only [Nat.succ_ne_zero, ↓reduceIte]
    by_cases hcond : 1 ≤ c ∧ s ∣ n ∧ r' + 1 + c - 1 ≤ n / s
    · rcases hcond with ⟨hc, hsn, hM⟩
      simp only [hc, hsn, hM, and_self, ↓reduceIte]
      set M := n / s
      have hnM : s * M = n := Nat.mul_div_cancel' hsn
      refine Finset.card_nbij
        (fun lam (i : Fin r') ↦ (sReduceYD s lam).rowLen (i.1 + 1) - 1)
        (fun lam hlam ↦ ?_) (fun lam₁ h₁ lam₂ h₂ heq ↦ ?_) (fun f hf ↦ ?_)
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hlam
        rcases hlam with ⟨hrem, hrcard, hccard⟩
        have hcol : (sReduceYD s lam).colLen 0 = r' + 1 := by
          rw [← partDivCount_eq_colLen_zero_sReduceYD lam hrem, hrcard]
        have hrow0 : (sReduceYD s lam).rowLen 0 = c := by
          rw [← sCellCount_eq_rowLen_zero_sReduceYD hs lam hrem, hccard]
        have hcardM : (sReduceYD s lam).card = M :=
          Nat.mul_left_cancel hs ((mul_sReduceSize_of_remSeq_eq_nil lam hrem).trans hnM.symm)
        rw [Finset.mem_coe, mem_rectPartitions_iff]; dsimp only
        refine ⟨fun i₁ i₂ hij ↦ Nat.sub_le_sub_right
            ((sReduceYD s lam).rowLen_anti _ _ (Nat.add_le_add_right hij 1)) 1,
          fun i ↦ Nat.sub_le_sub_right
            (hrow0 ▸ (sReduceYD s lam).rowLen_anti 0 (i.1 + 1) (Nat.zero_le _)) 1, ?_⟩
        have h1 : ∀ i : Fin r', 1 ≤ (sReduceYD s lam).rowLen (i.1 + 1) := fun i ↦
          YoungDiagram.mem_iff_lt_rowLen.mp
            (YoungDiagram.mem_iff_lt_colLen.mpr (by rw [hcol]; omega))
        have hsumM : c + ∑ i : Fin r', (sReduceYD s lam).rowLen (i.1 + 1) = M := by
          rw [← hcardM, YoungDiagram.card_eq_sum_range_rowLen (N := r' + 1) _ hcol.le,
            Finset.sum_range_succ', hrow0, ← Fin.sum_univ_eq_sum_range, add_comm]
        have hsub : ∑ i : Fin r', ((sReduceYD s lam).rowLen (i.1 + 1) - 1) + r' =
            ∑ i : Fin r', (sReduceYD s lam).rowLen (i.1 + 1) := by
          calc ∑ i : Fin r', ((sReduceYD s lam).rowLen (i.1 + 1) - 1) + r'
              = ∑ i : Fin r', ((sReduceYD s lam).rowLen (i.1 + 1) - 1) + ∑ _i : Fin r', 1 := by
                simp
            _ = ∑ i : Fin r', ((sReduceYD s lam).rowLen (i.1 + 1) - 1 + 1) :=
                Finset.sum_add_distrib.symm
            _ = _ := Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (h1 i)
        change ∑ i : Fin r', ((sReduceYD s lam).rowLen (i.1 + 1) - 1) = M - (r' + 1 + c - 1)
        omega
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        have hYD : sReduceYD s lam₁ = sReduceYD s lam₂ := by
          refine YoungDiagram.rowLen_injective (funext fun k ↦ ?_)
          have hcol₁ : (sReduceYD s lam₁).colLen 0 = r' + 1 := by
            rw [← partDivCount_eq_colLen_zero_sReduceYD lam₁ h₁.1, h₁.2.1]
          have hcol₂ : (sReduceYD s lam₂).colLen 0 = r' + 1 := by
            rw [← partDivCount_eq_colLen_zero_sReduceYD lam₂ h₂.1, h₂.2.1]
          rcases k with _ | k'
          · rw [← sCellCount_eq_rowLen_zero_sReduceYD hs lam₁ h₁.1,
              ← sCellCount_eq_rowLen_zero_sReduceYD hs lam₂ h₂.1, h₁.2.2, h₂.2.2]
          · by_cases hklt : k' < r'
            · have hi₁ : 1 ≤ (sReduceYD s lam₁).rowLen (k' + 1) :=
                YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
              have hi₂ : 1 ≤ (sReduceYD s lam₂).rowLen (k' + 1) :=
                YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
              have hfk := congrFun heq ⟨k', hklt⟩; dsimp only at hfk; omega
            · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega),
                YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)]
        apply YoungDiagram.ofPartition_injective
        rw [← (sBlowUpYD_sReduce_eq_iff s lam₁).mpr h₁.1,
          ← (sBlowUpYD_sReduce_eq_iff s lam₂).mpr h₂.1, hYD]
      · rw [Finset.mem_coe, mem_rectPartitions_iff] at hf
        rcases hf with ⟨hfa, hfb, hfsum⟩
        change ∑ i : Fin r', f i = M - (r' + 1 + c - 1) at hfsum
        let g : Fin (r' + 1) → ℕ := Fin.cons c fun i ↦ f i + 1
        have hga : Antitone g := by
          intro k₁ k₂ hk12; revert k₁ hk12
          refine Fin.cases (fun k₁ hk ↦ by rw [le_antisymm hk (Fin.zero_le k₁)])
            (fun i₂ ↦ Fin.cases
              (fun _ ↦ by simp only [g, Fin.cons_zero, Fin.cons_succ]; have := hfb i₂; omega)
              (fun i₁ hle ↦ by
                simp only [g, Fin.cons_succ]
                exact Nat.add_le_add_right (hfa (Fin.succ_le_succ_iff.mp hle)) 1)) k₂
        let D₀ := YoungDiagram.ofRowLensFin g hga
        have hD₀_row0 : D₀.rowLen 0 = c := by
          dsimp only [D₀]; simpa [g] using YoungDiagram.rowLen_ofRowLensFin g hga 0
        have hD₀_col : D₀.colLen 0 = r' + 1 := by
          apply le_antisymm (YoungDiagram.colLen_zero_ofRowLensFin_le g hga)
          by_contra! hlt
          have hz : D₀.rowLen r' = 0 :=
            D₀.rowLen_eq_zero_of_colLen_le (Nat.le_of_lt_succ hlt)
          rcases r' with _ | r''
          · omega
          · have hlast : D₀.rowLen (r'' + 1) = f (Fin.last r'') + 1 := by
              simpa [Fin.val_succ, Fin.val_last, g] using
                YoungDiagram.rowLen_ofRowLensFin g hga (Fin.succ (Fin.last r''))
            omega
        have hD₀_card : D₀.card = M := by
          dsimp only [D₀]
          rw [YoungDiagram.card_ofRowLensFin, Fin.sum_univ_succ]
          simp only [g, Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_fin, smul_eq_mul, mul_one]
          omega
        obtain ⟨hsred, hrem_nil⟩ :=
          sReduceYD_toPartition_sBlowUp hs D₀ (by rw [hD₀_card, hnM])
        refine ⟨(sBlowUpYD s D₀).toPartition
            (by rw [card_sBlowUpYD, hD₀_card, hnM] : (sBlowUpYD s D₀).card = n),
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrem_nil, ?_, ?_⟩), ?_⟩
        · rw [partDivCount_eq_colLen_zero_sReduceYD _ hrem_nil, hsred, hD₀_col]
        · rw [sCellCount_eq_rowLen_zero_sReduceYD hs _ hrem_nil, hsred, hD₀_row0]
        · ext i; dsimp only
          have hri : D₀.rowLen (i.1 + 1) = f i + 1 := YoungDiagram.rowLen_ofRowLensFin g hga i.succ
          rw [hsred, hri, Nat.add_sub_cancel]
    · rw [ite_eq_right hcond, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro lam - ⟨hrem, hrcard, hccard⟩; apply hcond
      have hcol : (sReduceYD s lam).colLen 0 = r' + 1 := by
        rw [← partDivCount_eq_colLen_zero_sReduceYD lam hrem, hrcard]
      have hrow0 : (sReduceYD s lam).rowLen 0 = c := by
        rw [← sCellCount_eq_rowLen_zero_sReduceYD hs lam hrem, hccard]
      have hc1 : 1 ≤ c := by
        rw [← hrow0]
        exact YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
      have hmul := mul_sReduceSize_of_remSeq_eq_nil lam hrem
      have hsn : s ∣ n := ⟨(sReduceYD s lam).card, hmul.symm⟩
      have hdiv : n / s = (sReduceYD s lam).card := by
        rcases hsn with ⟨M, rfl⟩
        rw [Nat.mul_div_cancel_left _ hs]
        exact (Nat.mul_left_cancel hs hmul).symm
      refine ⟨hc1, hsn, ?_⟩
      rw [hdiv, YoungDiagram.card_eq_sum_range_rowLen (N := r' + 1) _ hcol.le,
        Finset.sum_range_succ', hrow0]
      have hge1 : r' ≤ ∑ x ∈ Finset.range r', (sReduceYD s lam).rowLen (x + 1) := by
        calc r' = ∑ _x ∈ Finset.range r', 1 := by simp
          _ ≤ _ := Finset.sum_le_sum fun x hx ↦ YoungDiagram.mem_iff_lt_rowLen.mp
              (YoungDiagram.mem_iff_lt_colLen.mpr
                (by rw [hcol]; have := Finset.mem_range.mp hx; omega))
      omega

/-- `[R^r C^c]`-slice of `emptyPartSeries s A` (`0 < s`). -/
theorem coeffRC_emptyPartSeries {s : ℕ} (hs : 0 < s) (r c : ℕ) (A : Type*) [CommSemiring A] :
    coeffRC r c (emptyPartSeries s A) =
      if r = 0 then coeffRC 0 c 1 else coeffRC r c (zeroTerm s r A) := by
  split_ifs with hr0
  · subst hr0; ext n
    rw [coeff_coeffRC, coeff_emptyPartSeries, coeff_coeffRC, MvPowerSeries.coeff_one]
    simp only [fin3Exp_apply_zero, fin3Exp_apply_one, fin3Exp_apply_two, partCount_nil hs n 0 c,
      ↓reduceIte]
    by_cases hnc : n = 0 ∧ c = 0
    · rcases hnc with ⟨rfl, rfl⟩; simp
    · rw [ite_eq_right hnc, Nat.cast_zero, ite_eq_right]
      intro h; exact hnc ⟨by simpa using congrArg (· 0) h, by simpa using congrArg (· 2) h⟩
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    rw [coeffRC_zeroTerm]
    by_cases hc : 1 ≤ c
    · rw [ite_eq_left ⟨rfl, hc⟩]
      have hqb : qBinom ((PowerSeries.X : PowerSeries A) ^ s) (c + r - 2) (c - 1) =
          ∑ j ∈ Finset.Iic ((r - 1) * (c - 1)),
            ((rectPartitions (r - 1) (c - 1) j).card : PowerSeries A) *
              ((PowerSeries.X : PowerSeries A) ^ s) ^ j := by
        rw [sum_Iic_card_rectPartitions_mul_pow _ (r - 1) (c - 1),
          ← qBinom_sub_self _ (Nat.le_add_right (r - 1) (c - 1))]
        congr 1 <;> omega
      rw [hqb, Finset.mul_sum]; ext n
      rw [coeff_coeffRC, coeff_emptyPartSeries, fin3Exp_apply_zero, fin3Exp_apply_one,
        fin3Exp_apply_two, partCount_nil hs n r c, ite_eq_right hr0, map_sum]
      have hterm (j : ℕ) :
          PowerSeries.coeff n (((PowerSeries.X : PowerSeries A) ^ s) ^ (r + c - 1) *
              (((rectPartitions (r - 1) (c - 1) j).card : PowerSeries A) *
                ((PowerSeries.X : PowerSeries A) ^ s) ^ j)) =
            if n = s * (r + c - 1 + j) then
              ((rectPartitions (r - 1) (c - 1) j).card : A)
            else 0 := by
        have hrew_j : ((PowerSeries.X : PowerSeries A) ^ s) ^ (r + c - 1) *
            (((rectPartitions (r - 1) (c - 1) j).card : PowerSeries A) *
              ((PowerSeries.X : PowerSeries A) ^ s) ^ j) =
            PowerSeries.C ((rectPartitions (r - 1) (c - 1) j).card : A) *
              PowerSeries.X ^ (s * (r + c - 1 + j)) := by
          rw [map_natCast, ← pow_mul, ← pow_mul,
            show s * (r + c - 1 + j) = s * (r + c - 1) + s * j by ring, pow_add]; ring
        rw [hrew_j, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
        split_ifs <;> simp
      simp_rw [hterm]
      by_cases hdiv : s ∣ n ∧ r + c - 1 ≤ n / s
      · simp only [hc, hdiv.1, hdiv.2, and_self, ↓reduceIte]
        set j₀ := n / s - (r + c - 1)
        have hn_eq : n = s * (r + c - 1 + j₀) := by
          rw [show r + c - 1 + j₀ = n / s by omega, Nat.mul_div_cancel' hdiv.1]
        by_cases hj₀ : j₀ ≤ (r - 1) * (c - 1)
        · rw [Finset.sum_eq_single j₀]
          · rw [ite_eq_left hn_eq]
          · intro j _ hjne
            exact ite_eq_right fun hnj ↦ hjne (by
              have := Nat.mul_left_cancel hs (hnj.symm.trans hn_eq); omega)
          · intro hnot; exact absurd (Finset.mem_Iic.mpr hj₀) hnot
        · rw [card_rectPartitions_eq_zero_of_mul_lt (by omega), Nat.cast_zero]
          symm; refine Finset.sum_eq_zero fun j hj ↦ ite_eq_right fun hnj ↦ hj₀ ?_
          have h1 := Nat.mul_left_cancel hs (hnj.symm.trans hn_eq)
          have h2 := Finset.mem_Iic.mp hj; omega
      · have hnot : ¬ (1 ≤ c ∧ s ∣ n ∧ r + c - 1 ≤ n / s) := fun h ↦ hdiv ⟨h.2.1, h.2.2⟩
        rw [ite_eq_right hnot, Nat.cast_zero]; symm
        refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun hnj ↦ hdiv ?_
        exact ⟨⟨r + c - 1 + j, hnj⟩, by rw [hnj, Nat.mul_div_cancel_left _ hs]; omega⟩
    · rw [ite_eq_right (by simp [hc])]
      ext n
      rw [coeff_coeffRC, coeff_emptyPartSeries, fin3Exp_apply_zero, fin3Exp_apply_one,
        fin3Exp_apply_two, partCount_nil hs n r c, ite_eq_right hr0,
        ite_eq_right (by simp [hc]), Nat.cast_zero, map_zero]

/-- `Lemma \ref{zero}` (`formalSum` form): generating series of partitions with empty remainder
sequence equals $1 + \sum_{k \ge 1} R^k \frac{C Q^k}{(C Q; Q)_k}$. -/
theorem emptyPartSeries_eq_one_add_formalSum {s : ℕ} (hs : 0 < s) (A : Type*) [CommSemiring A] :
    emptyPartSeries s A = 1 + formalSum fun k : {k : ℕ // 1 ≤ k} ↦ zeroTerm s k.1 A := by
  refine ext_coeffRC fun r c ↦ ?_
  rw [coeffRC_add, coeffRC_emptyPartSeries hs]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [ite_eq_left rfl, coeffRC_formalSum_eq_sum 0 c _ ∅, Finset.sum_empty, add_zero]
    intro k _; rw [coeffRC_zeroTerm]; exact ite_eq_right (by have := k.2; omega)
  · rw [ite_eq_right hr.ne', coeffRC_one, ite_eq_right (by simp [hr.ne']), zero_add,
      coeffRC_formalSum_eq_sum r c _ {⟨r, hr⟩}, Finset.sum_singleton]
    intro k hk; rw [Finset.mem_singleton] at hk
    rw [coeffRC_zeroTerm]
    exact ite_eq_right fun h ↦ hk (Subtype.ext h.1.symm)

/-- `Lemma \ref{zero}` (explicit multi-index finite-sum form over `k ∈ Finset.Icc 1 (e 1)`). -/
theorem emptyPartSeries_eq_one_add_sum {s : ℕ} (hs : 0 < s) (A : Type*) [CommSemiring A] :
    emptyPartSeries s A =
      1 + mkMvSeries fun e : Fin 3 →₀ ℕ ↦
        ∑ k ∈ Finset.Icc 1 (e 1), MvPowerSeries.coeff e (zeroTerm s k A) := by
  rw [emptyPartSeries_eq_one_add_formalSum hs A]
  congr 1; ext e
  rw [coeff_formalSum_eq_sum _ e (subIccFinset 1 (e 1)), coeff_mkMvSeries, sum_subIccFinset]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [dite_eq_left (Finset.mem_Icc.mp hk).1]
  · intro k hk
    rw [mem_subIccFinset_iff] at hk
    exact coeff_zeroTerm_eq_zero_of (Or.inl (by omega))

end Papers.arxiv_2407_16043
