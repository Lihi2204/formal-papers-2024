module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Castaño, José Patricio Díaz Varela,
   Gabriel Savoy, "Strong standard completeness theorems for S5-modal Lukasiewicz logics",
   arXiv:2408.04757, https://arxiv.org/abs/2408.04757v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_04757.BoundedWidthAlgebra

/-!
# Simple Monadic MV-Algebras and Standard Functional Embeddings

Formalizes the multiplicative Archimedean simplicity criterion for MV-chains, the Hölder-radical
embedding of simple monadic MV-algebras into standard functional monadic MV-algebras over their
maximal-filter spaces, the maximal-filter cardinality bound on bounded-width FSI monadic
MV-algebras, and the finite-domain standard embedding of bounded-width simple monadic MV-algebras
from Section 3 (`main.tex` lines 542–571 and 608–621) of Castaño, Díaz Varela, and Savoy
(`arXiv:2408.04757v1`), proved completely under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_04757.isSimple_of_mvChain_pow_archimedean`: multiplicative Archimedean
  criterion ensuring that an MV-chain is simple.
- `IsSimpleMonadicMV.isMonadicFSI`, `IsSimpleMonadicMV.nonempty_maxMVFilter`,
  `card_maxMVFilter_le_of_hasWidthLe`: FSI status, nonemptiness of `MaxMVFilter A` for simple
  monadic MV-algebras, and the upper bound `Nat.card (MaxMVFilter A) ≤ k` under `HasWidthLe A k`.
- `simple_monadic_embedding_standard`, `simple_monadic_monadicMVHom_standard`: injective standard
  functional representation `A ↪ StandardFunctionalMMV (MaxMVFilter A)` of any simple monadic
  MV-algebra `A` in both `MVHom` and bundled `MonadicMVHom` forms.
- `simple_widthLe_embedding_standard`, `simple_widthLe_embedding_ofFintypeMVChain`,
  `simple_hasWidth_embedding_standard`: finite-world standard embeddings into
  `StandardFunctionalMMV (Fin r)` (`1 ≤ r ≤ k`) and `StandardFunctionalMMV (Fin k)`.

## Source correspondence

-  (`main.tex` lines 542–548, `arXiv:2408.04757v1`):
  `isSimple_of_mvChain_pow_archimedean`.
-  (`main.tex` lines
  560–570): `IsSimpleMonadicMV.nonempty_maxMVFilter`, `simple_monadic_embedding_standard`,
  `simple_monadic_monadicMVHom_standard`.
- Maximal-filter bound on FSI monadic MV-algebras of width `≤ k` (`main.tex` lines 608–614):
  `IsSimpleMonadicMV.isMonadicFSI`, `card_maxMVFilter_le_of_hasWidthLe`.
-  (`main.tex`
  lines 618–621): `simple_widthLe_embedding_standard`,
  `simple_widthLe_embedding_ofFintypeMVChain`, `simple_hasWidth_embedding_standard`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_04757

open MVAlgebra MonadicMVAlgebra

/-! ### Section 1: Multiplicative Archimedean Simplicity Criterion for MV-Chains -/

section ArchimedeanSimplicity

/-- Multiplicative Archimedean simplicity criterion: an MV-chain `A` in which every common lower
bound `a` of `{b^n | n ≥ 1}` satisfies `a = a * b` is simple. -/
theorem isSimple_of_mvChain_pow_archimedean {A : Type*} [MVAlgebra A] (hchain : IsMVChain A)
    (hpow : ∀ a b : A, (∀ n : ℕ, 1 ≤ n → mvLe a (mvPow b n)) → a = mvMul a b) :
    MVAlgebra.IsSimple A := by
  have hlb_zero {b : A} (hb : b ≠ mvOne) {a : A}
      (ha : ∀ n : ℕ, 1 ≤ n → mvLe a (mvPow b n)) : a = mvZero := by
    have hneg : mvNeg a = mvImp b (mvNeg a) := by
      rw [mvImp_def, mvAdd_comm, ← mvNeg_mvMul, ← hpow a b ha]
    have hsup : mvSup b (mvNeg a) = mvOne := by
      rw [mvSup_eq_mvSub_mvAdd, ← mvNeg_mvImp, ← hneg, ← mvImp_def, mvImp_self]
    rcases (isMVChain_iff.mp hchain).2 b (mvNeg a) with hbna | hnab
    · rw [mvSup_eq_right_of_mvLe hbna] at hsup
      rw [← mvNeg_neg a, hsup, mvNeg_one]
    · rw [mvSup_comm, mvSup_eq_right_of_mvLe hnab] at hsup
      exact absurd hsup hb
  have hnilp {b : A} (hb : b ≠ mvOne) : ∃ n : ℕ, mvPow b n = mvZero := by
    have hex_le : ∃ n : ℕ, 1 ≤ n ∧ mvLe (mvPow b n) (mvNeg b) := by
      by_contra! hall
      have hnb0 := hlb_zero hb fun n hn ↦
        ((isMVChain_iff.mp hchain).2 (mvPow b n) (mvNeg b)).resolve_left (hall n hn)
      exact hb (by rw [← mvNeg_neg b, hnb0, ← mvOne_def])
    obtain ⟨n, _, hn⟩ := hex_le
    exact ⟨n + 1, mvLe_zero_iff.mp (by
      rw [mvPow_succ, ← mvNeg_mvMul_self b]
      exact mvMul_mono hn (mvLe_refl b))⟩
  rw [MVAlgebra.isSimple_iff_isArchimedean_and_isChain]
  refine ⟨isArchimedeanMV_iff.mpr fun x hx ↦ ?_, hchain⟩
  by_contra hx0
  obtain ⟨n, hn⟩ := hnilp (b := mvNeg x) fun h1 ↦ hx0 (by rw [← mvNeg_neg x, h1, mvNeg_one])
  have hle_nx := (isInfinitesimal_iff_forall_mvNSMul_le_mvNeg x).mp hx n
  rw [show mvNSMul n x = mvOne by rw [← mvNeg_neg (mvNSMul n x), mvNeg_mvNSMul, hn, ← mvOne_def],
    one_mvLe_iff] at hle_nx
  exact hx0 (by rw [← mvNeg_neg x, hle_nx, mvNeg_one])

end ArchimedeanSimplicity

/-! ### Section 2: Maximal MV-Filters and Radical Triviality in Simple Monadic MV-Algebras -/

section MaximalFiltersAndRadical

/-- Every simple monadic MV-algebra is finitely subdirectly irreducible (`IsMonadicFSI`). -/
theorem IsSimpleMonadicMV.isMonadicFSI {A : Type*} [MonadicMVAlgebra A]
    (hS : IsSimpleMonadicMV A) : IsMonadicFSI A := by
  rw [isSimpleMonadicMV_iff] at hS
  exact isMonadicFSI_iff.mpr ⟨hS.1, fun c₁ _ hinf ↦
    (hS.2 c₁).imp id fun htop ↦ by simpa [htop] using hinf⟩

/-- Every simple monadic MV-algebra possesses at least one maximal deductive MV-filter. -/
theorem IsSimpleMonadicMV.nonempty_maxMVFilter {A : Type*} [MonadicMVAlgebra A]
    (hS : IsSimpleMonadicMV A) : Nonempty (MaxMVFilter A) := by
  let _ : Nontrivial A := (isSimpleMonadicMV_iff.mp hS).1
  obtain ⟨J, hJ⟩ := MVAlgebra.exists_isMaximal_of_nontrivial A
  exact ⟨⟨MVAlgebra.Filter.negEquivIdeal.symm J,
    (MVAlgebra.Filter.negEquivIdeal_isMaximal_iff _).mp (by simpa using hJ)⟩⟩

private theorem mvMul_mvNSMul_eq_zero_of_isInfinitesimal {B : Type*} [MVAlgebra B] {x : B}
    (hx : IsInfinitesimal x) (m k : ℕ) : mvMul (mvNSMul m x) (mvNSMul k x) = mvZero := by
  induction k generalizing m with
  | zero => rw [mvNSMul_zero, mvMul_zero]
  | succ k ih =>
    have hvu : IsPartialAddDefined (mvNSMul k x) (mvNSMul m x) :=
      isPartialAddDefined_iff.mpr (by rw [mvMul_comm]; exact ih m)
    have hsplit : mvNSMul m x = mvMul (mvAdd (mvNSMul m x) (mvNSMul k x)) (mvNeg (mvNSMul k x)) :=
      by rw [mvAdd_comm, ← mvSub_def, hvu.mvSub_mvAdd_self]
    rw [mvNSMul_succ, hsplit, ← mvNSMul_add, mvMul_assoc]
    refine mvLe_zero_iff.mp ?_
    have hzero : mvMul (mvNSMul (m + k) x) x = mvZero := isPartialAddDefined_iff.mp
      ((isPartialNSMulDefined_succ (m + k) x).mp (isInfinitesimal_iff.mp hx (m + k))).2
    exact hzero ▸ mvMul_mono (mvLe_refl _)
      (by rw [mvMul_comm, ← mvSub_def]; exact mvSub_mvAdd_le_right _ _)

private theorem forall_mem_maxMVFilter_iff {A : Type*} [MVAlgebra A] {a : A} :
    (∀ M : MaxMVFilter A, a ∈ M.1) ↔ ∀ n : ℕ, mvNSMul 2 (mvPow a n) = mvOne := by
  have hrad : (∀ M : MaxMVFilter A, a ∈ M.1) ↔ mvNeg a ∈ radical A := by
    rw [mem_radical]
    exact ⟨fun h J hJ ↦ by
        simpa [MVAlgebra.Filter.mem_negEquivIdeal_symm] using h
          (⟨MVAlgebra.Filter.negEquivIdeal.symm J,
            (MVAlgebra.Filter.negEquivIdeal_isMaximal_iff _).mp (by simpa using hJ)⟩ :
            MaxMVFilter A),
      fun h M ↦ by
        simpa [MVAlgebra.Filter.mem_negEquivIdeal] using
          h (MVAlgebra.Filter.negEquivIdeal M.1)
            ((MVAlgebra.Filter.negEquivIdeal_isMaximal_iff M.1).mpr M.2)⟩
  rw [hrad, mem_radical_iff_isInfinitesimal]
  refine ⟨fun hinf n ↦ ?_,
    fun h2 ↦ (isInfinitesimal_iff_forall_mvNSMul_le_mvNeg _).mpr fun n ↦ ?_⟩
  · have h0 := mvMul_mvNSMul_eq_zero_of_isInfinitesimal hinf n n
    rw [← mvNeg_mvPow] at h0
    rw [mvNSMul_succ, mvNSMul_one, ← mvNeg_neg (mvAdd _ _), mvNeg_mvAdd, h0, ← mvOne_def]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [mvNSMul_zero]; exact zero_mvLe _
    · rw [mvNeg_neg, ← mvNeg_mvPow, mvLe_iff_mvImp_eq_one, mvImp_def, mvNeg_neg]
      have h1 : mvOne = mvAdd (mvPow a n) (mvPow a n) := by
        have := (h2 n).symm; rwa [mvNSMul_succ, mvNSMul_one] at this
      exact one_mvLe_iff.mp (h1 ▸ mvAdd_mono (mvLe_refl _)
        (by simpa [mvPow_one] using mvPow_antitone_exp a hn))

/-- An FSI monadic MV-algebra of width `≤ k` has at most `k` maximal filters. -/
theorem card_maxMVFilter_le_of_hasWidthLe {A : Type*} [MonadicMVAlgebra A]
    (hFSI : IsMonadicFSI A) {k : ℕ} (hw : HasWidthLe A k) :
    Finite (MaxMVFilter A) ∧ Nat.card (MaxMVFilter A) ≤ k := by
  let S : Set (MVAlgebra.Filter A) := {M : MVAlgebra.Filter A | M.IsMaximal}
  have hS : S.Finite ∧ S.ncard ≤ k :=
    hFSI.finite_and_ncard_le_of_pairwise_incomparable_isPrime hw
      (fun _ hM ↦ hM.isPrime)
      fun {M₁} hM₁ {_} hM₂ hne hle ↦ hM₂.ne_top
        (((MVAlgebra.Filter.isMaximal_iff M₁).mp hM₁).2 (lt_of_le_of_ne hle hne))
  have _ : Fintype S := hS.1.fintype
  have _ : Fintype (MaxMVFilter A) := Fintype.ofEquiv S (Equiv.refl S)
  refine ⟨inferInstance, ?_⟩
  have hcard : Nat.card (MaxMVFilter A) = S.ncard := by
    rw [Nat.card_eq_fintype_card, Set.ncard_eq_toFinset_card S hS.1, Set.Finite.card_toFinset]
    exact Fintype.card_congr (Equiv.refl S)
  exact hcard ▸ hS.2

end MaximalFiltersAndRadical

/-! ### Section 3: Standard Functional Embeddings of Simple and Bounded-Width Algebras -/

section StandardEmbeddings

/-- Every simple monadic MV-algebra `A` embeds injectively into the `MaxMVFilter A`-indexed
standard functional monadic MV-algebra `StandardFunctionalMMV (MaxMVFilter A)`, preserving
`mExists` as pointwise `⨆` and `mForall` as pointwise `⨅`. -/
theorem simple_monadic_embedding_standard {A : Type*} [MonadicMVAlgebra A]
    (hS : IsSimpleMonadicMV A) :
    Nonempty (MaxMVFilter A) ∧
      ∃ f : @MVHom A (StandardFunctionalMMV (MaxMVFilter A)) _ FunctionalMMV.instMVAlgebra,
        Function.Injective f ∧ (∀ a : A, f (mExists a) = mExists (f a)) ∧
        (∀ a : A, f (mForall a) = mForall (f a)) := by
  have hntA : Nontrivial A := (isSimpleMonadicMV_iff.mp hS).1
  have hSE : MVAlgebra.IsSimple (existsSubalgebra A) :=
    isSimpleMonadicMV_iff_isSimple_existsSubalgebra.mp hS
  have hrad_one {a : A} (ha : ∀ M : MaxMVFilter A, a ∈ M.1) : a = mvOne := by
    by_contra hne
    have hall_2 (n : ℕ) : mvNSMul 2 (mvPow (mForall a) n) = mvOne := by
      rw [← mForall_mvPow, ← mForall_mvNSMul, forall_mem_maxMVFilter_iff.mp ha n, mForall_mvOne]
    have hneg_ne0 : mvNeg (mForallElem a) ≠ mvZero := fun h0 ↦ by
      have h1 : mForallElem a = mvOne := by rw [← mvNeg_neg (mForallElem a), h0, ← mvOne_def]
      have h1A : mForall a = mvOne := by simpa [coe_mForallElem] using congrArg Subtype.val h1
      exact hne (one_mvLe_iff.mp (h1A ▸ mForall_mvLe a))
    have htop : Ideal.principal (mvNeg (mForallElem a)) = ⊤ :=
      (hSE.eq_bot_or_eq_top _).resolve_left fun hbot ↦
        hneg_ne0 (Ideal.mem_bot.mp (hbot ▸ Ideal.mem_principal_self _))
    obtain ⟨m, hm⟩ := Ideal.mem_principal_iff.mp (htop ▸ Ideal.mem_top mvOne)
    have hmA : mvLe (mvOne : A) (mvNeg (mvPow (mForall a) m)) := by
      have hm' := (existsSubalgebra A).subtype.map_mvLe hm
      rwa [MVSubalgebra.subtype_apply, MVSubalgebra.coe_mvOne,
        (existsSubalgebra A).subtype.map_mvNSMul, MVSubalgebra.subtype_apply,
        MVSubalgebra.coe_mvNeg, coe_mForallElem, ← mvNeg_mvPow] at hm'
    have hpow0 : mvPow (mForall a) m = mvZero := by
      rw [← mvNeg_neg (mvPow _ _), one_mvLe_iff.mp hmA, mvNeg_one]
    exact nontrivial_iff_mvOne_ne_mvZero.mp hntA
      ((hall_2 m).symm.trans (by rw [hpow0, mvNSMul_mvZero]))
  let hM_id (M : MaxMVFilter A) : (MVAlgebra.Filter.negEquivIdeal M.1).IsMaximal :=
    (MVAlgebra.Filter.negEquivIdeal_isMaximal_iff M.1).mpr M.2
  let f : @MVHom A (StandardFunctionalMMV (MaxMVFilter A)) _ FunctionalMMV.instMVAlgebra :=
    ⟨fun a ↦ ⟨fun M ↦ (hM_id M).unitIntervalHom a⟩,
     FunctionalMMV.ext fun M ↦ (hM_id M).unitIntervalHom.map_mvZero,
     fun a ↦ FunctionalMMV.ext fun M ↦ (hM_id M).unitIntervalHom.map_mvNeg a,
     fun a b ↦ FunctionalMMV.ext fun M ↦ (hM_id M).unitIntervalHom.map_mvAdd a b⟩
  have hconst_E (c : existsSubalgebra A) (M M' : MaxMVFilter A) : f c.1 M = f c.1 M' := by
    let φ₁ := (hM_id M).unitIntervalHom.comp (existsSubalgebra A).subtype
    let φ₂ := (hM_id M').unitIntervalHom.comp (existsSubalgebra A).subtype
    exact DFunLike.congr_fun ((hSE.eq_unitIntervalHom φ₁).trans (hSE.eq_unitIntervalHom φ₂).symm) c
  have hf_inj : Function.Injective f := fun x y hxy ↦ by
    have himp (u v : A) (huv : ∀ M : MaxMVFilter A, mvLe (f u M) (f v M)) : mvLe u v := by
      rw [mvLe_iff_mvImp_eq_one]; refine hrad_one fun M ↦ ?_
      have hker : mvNeg (mvImp u v) ∈ Ideal.ker (hM_id M).unitIntervalHom := by
        have huv1 : mvImp ((hM_id M).unitIntervalHom u) ((hM_id M).unitIntervalHom v) = mvOne :=
          mvLe_iff_mvImp_eq_one.mp (huv M)
        rw [Ideal.mem_ker, (hM_id M).unitIntervalHom.map_mvNeg,
          (hM_id M).unitIntervalHom.map_mvImp, huv1, mvNeg_one]
      rwa [(hM_id M).ker_unitIntervalHom, MVAlgebra.Filter.mem_negEquivIdeal, mvNeg_neg] at hker
    exact mvLe_antisymm (himp x y fun M ↦ by rw [congrArg (· M) hxy]; exact mvLe_refl _)
      (himp y x fun M ↦ by rw [congrArg (· M) hxy]; exact mvLe_refl _)
  have hf_mExists (a : A) (M : MaxMVFilter A) :
      f (mExists a) M = ⨆ M' : MaxMVFilter A, f a M' := by
    let b := mvImp (mExists a) a
    have hb_prop : (MVAlgebra.Filter.principal b).IsProper :=
      (MVAlgebra.Filter.isProper_iff _).mpr fun h0 ↦ by
        obtain ⟨n, hn⟩ := MVAlgebra.Filter.mem_principal_iff.mp h0
        exact nontrivial_iff_mvOne_ne_mvZero.mp hntA
          ((show (mvOne : A) = mvPow (mExists b) n by rw [mExists_mvImp_mExists_self, mvOne_mvPow])
            |>.trans
              ((mExists_mvPow b n).symm.trans (by rw [mvLe_zero_iff.mp hn, mExists_mvZero])))
    obtain ⟨M₀, hM₀, hbM₀⟩ := hb_prop.exists_le_isMaximal
    let MStar : MaxMVFilter A := ⟨M₀, hM₀⟩
    have hmk_MStar_f : MStar.1.quotientMk a = MStar.1.quotientMk (mExists a) :=
      (MStar.1.quotientMk_eq_iff).mpr
        ⟨mvLe_iff_mvImp_eq_one.mp (mvLe_mExists a) ▸ MStar.1.mvOne_mem,
         MVAlgebra.Filter.principal_le_iff.mp hbM₀⟩
    have hmk_MStar : (MVAlgebra.Filter.negEquivIdeal MStar.1).quotientMk a =
        (MVAlgebra.Filter.negEquivIdeal MStar.1).quotientMk (mExists a) := by
      simpa only [MVAlgebra.Filter.quotientEquivIdealQuotient_quotientMk] using
        congrArg MStar.1.quotientEquivIdealQuotient hmk_MStar_f
    have heq_MStar : f a MStar = f (mExists a) MStar :=
      congrArg (hM_id MStar).quotientUnitIntervalHom hmk_MStar
    have hconst_a (M₁ M₂ : MaxMVFilter A) : f (mExists a) M₁ = f (mExists a) M₂ := by
      simpa [coe_mExistsElem] using hconst_E (mExistsElem a) M₁ M₂
    rw [(hconst_a M MStar).trans heq_MStar.symm]
    refine le_antisymm (le_iSup (fun M' ↦ f a M') MStar) (iSup_le fun M' ↦ ?_)
    have hle' : mvLe (f a M') (f (mExists a) M') :=
      (hM_id M').unitIntervalHom.map_mvLe (mvLe_mExists a)
    rw [hconst_a M' MStar, ← heq_MStar] at hle'; exact mvLe_icc_iff.mp hle'
  have hf_mForall (a : A) (M : MaxMVFilter A) :
      f (mForall a) M = ⨅ M' : MaxMVFilter A, f a M' := by
    rw [mForall_eq_mvNeg_mExists_mvNeg a, f.map_mvNeg, FunctionalMMV.mvNeg_apply,
      hf_mExists (mvNeg a) M]
    refine le_antisymm (le_iInf fun M' ↦ ?_) ?_
    · have hmv := mvNeg_mvLe_mvNeg_iff.mpr
        (mvLe_icc_iff.mpr (le_iSup (fun M'' ↦ f (mvNeg a) M'') M'))
      rw [← FunctionalMMV.mvNeg_apply, ← f.map_mvNeg, mvNeg_neg] at hmv
      exact mvLe_icc_iff.mp hmv
    · have hu : (⨆ M' : MaxMVFilter A, f (mvNeg a) M') ≤ mvNeg (⨅ M'' : MaxMVFilter A, f a M'') :=
        iSup_le fun M' ↦ by
          have hmv := mvNeg_mvLe_mvNeg_iff.mpr (mvLe_icc_iff.mpr (iInf_le (fun M'' ↦ f a M'') M'))
          rw [← FunctionalMMV.mvNeg_apply, ← f.map_mvNeg] at hmv
          exact mvLe_icc_iff.mp hmv
      have hmv' := mvNeg_mvLe_mvNeg_iff.mpr (mvLe_icc_iff.mpr hu)
      rw [mvNeg_neg] at hmv'; exact mvLe_icc_iff.mp hmv'
  exact ⟨hS.nonempty_maxMVFilter, f, hf_inj,
    fun a ↦ FunctionalMMV.ext fun M ↦
      (FunctionalMMV.mExists_unitInterval_apply _ M).symm ▸ hf_mExists a M,
    fun a ↦ FunctionalMMV.ext fun M ↦
      (FunctionalMMV.mForall_unitInterval_apply _ M).symm ▸ hf_mForall a M⟩

/-- Bundled `MonadicMVHom` form of the standard functional embedding of a simple monadic
MV-algebra `A` into `StandardFunctionalMMV (MaxMVFilter A)` equipped with
`FunctionalMMV.ofUnitInterval`. -/
theorem simple_monadic_monadicMVHom_standard {A : Type*} [MonadicMVAlgebra A]
    (hS : IsSimpleMonadicMV A) :
    Nonempty (MaxMVFilter A) ∧
      ∃ f : @MonadicMVHom A (StandardFunctionalMMV (MaxMVFilter A)) _
          (FunctionalMMV.ofUnitInterval (MaxMVFilter A)),
        Function.Injective f := by
  let _ : MonadicMVAlgebra (StandardFunctionalMMV (MaxMVFilter A)) :=
    FunctionalMMV.ofUnitInterval (MaxMVFilter A)
  obtain ⟨hne, fMV, hf_inj, hf_mE, hf_mA⟩ := simple_monadic_embedding_standard hS
  refine ⟨hne, ⟨fMV, fun a ↦ ?_, fun a ↦ ?_⟩, hf_inj⟩
  · exact (hf_mE a).trans
      (congrFun (FunctionalMMV.mExists_ofUnitInterval_eq (MaxMVFilter A)).symm (fMV a))
  · exact (hf_mA a).trans
      (congrFun (FunctionalMMV.mForall_ofUnitInterval_eq (MaxMVFilter A)).symm (fMV a))

private theorem exists_pullback_fin_standard {A Y : Type*} [MonadicMVAlgebra A] {m : ℕ}
    (f : @MVHom A (StandardFunctionalMMV Y) _ FunctionalMMV.instMVAlgebra)
    (hf_inj : Function.Injective f) (hf_mE : ∀ a : A, f (mExists a) = mExists (f a))
    (π : Fin m → Y) (σ : Y → Fin m) (hπσ : ∀ y : Y, π (σ y) = y) :
    ∃ g : @MonadicMVHom A (StandardFunctionalMMV (Fin m)) _ (FunctionalMMV.ofUnitInterval (Fin m)),
      Function.Injective g := by
  let _ : MonadicMVAlgebra (StandardFunctionalMMV (Fin m)) := FunctionalMMV.ofUnitInterval (Fin m)
  let gMV : MVHom A (StandardFunctionalMMV (Fin m)) :=
    ⟨fun a ↦ ⟨fun i ↦ f a (π i)⟩,
     FunctionalMMV.ext fun i ↦ by change f mvZero (π i) = mvZero; rw [f.map_mvZero]; rfl,
     fun a ↦ FunctionalMMV.ext fun i ↦ by change f (mvNeg a) (π i) = _; rw [f.map_mvNeg]; rfl,
     fun a b ↦ FunctionalMMV.ext fun i ↦ by change f (mvAdd a b) (π i) = _; rw [f.map_mvAdd]; rfl⟩
  have hg_mE (a : A) : gMV (mExists a) = mExists (gMV a) := by
    refine FunctionalMMV.ext fun i ↦ ?_
    rw [FunctionalMMV.mExists_ofUnitInterval_apply]
    have hm := congrArg (fun u : StandardFunctionalMMV Y ↦ u (π i)) (hf_mE a)
    rw [FunctionalMMV.mExists_unitInterval_apply] at hm
    exact hm.trans (le_antisymm
      (iSup_le fun y ↦ le_iSup_of_le (σ y) (by change f a y ≤ f a (π (σ y)); rw [hπσ]))
      (iSup_le fun j ↦ le_iSup (fun y ↦ f a y) (π j)))
  have hg_mA (a : A) : gMV (mForall a) = mForall (gMV a) := by
    rw [mForall_eq_mvNeg_mExists_mvNeg a, gMV.map_mvNeg, hg_mE (mvNeg a), gMV.map_mvNeg,
      ← mForall_eq_mvNeg_mExists_mvNeg]
  let g : MonadicMVHom A (StandardFunctionalMMV (Fin m)) := ⟨gMV, hg_mE, hg_mA⟩
  refine ⟨g, fun x y hxy ↦ hf_inj (FunctionalMMV.ext fun z ↦ ?_)⟩
  have hxy' : gMV x = gMV y := by simpa only [g, ← MonadicMVHom.toMVHom_apply] using hxy
  have hval (w : A) : gMV w (σ z) = f w z := by change f w (π (σ z)) = f w z; rw [hπσ]
  exact (hval x).symm.trans
    ((congrArg (fun u : StandardFunctionalMMV (Fin m) ↦ u (σ z)) hxy').trans (hval y))

/-- Every simple monadic MV-algebra `A` of width `≤ k` embeds as a monadic MV-algebra into
`StandardFunctionalMMV (Fin r)` (`⟨[0, 1]_Ł^r, ∃_∨, ∀_∧⟩`) for some `1 ≤ r ≤ k`, and hence also
into `StandardFunctionalMMV (Fin k)`. -/
theorem simple_widthLe_embedding_standard {A : Type*} [MonadicMVAlgebra A]
    (hS : IsSimpleMonadicMV A) {k : ℕ} (hw : HasWidthLe A k) :
    (∃ (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ k)
      (g : @MonadicMVHom A (StandardFunctionalMMV (Fin r)) _
        (FunctionalMMV.ofUnitInterval (Fin r))),
      Function.Injective g) ∧
    (∃ h : @MonadicMVHom A (StandardFunctionalMMV (Fin k)) _
        (FunctionalMMV.ofUnitInterval (Fin k)),
      Function.Injective h) := by
  obtain ⟨_, f, hf_inj, hf_mE, _⟩ := simple_monadic_embedding_standard hS
  obtain ⟨_, hcard_le⟩ := card_maxMVFilter_le_of_hasWidthLe hS.isMonadicFSI hw
  let _ : Fintype (MaxMVFilter A) := Fintype.ofFinite (MaxMVFilter A)
  let r := Fintype.card (MaxMVFilter A)
  have hr_le : r ≤ k := by simpa [r, Nat.card_eq_fintype_card] using hcard_le
  have hr_pos : 1 ≤ r := Fintype.card_pos
  let e : MaxMVFilter A ≃ Fin r := Fintype.equivFin (MaxMVFilter A)
  obtain ⟨g, hg_inj⟩ := exists_pullback_fin_standard f hf_inj hf_mE e.symm e e.symm_apply_apply
  let padIdx : Fin k → Fin r := fun j ↦ if hj : j.1 < r then ⟨j.1, hj⟩ else ⟨0, hr_pos⟩
  obtain ⟨h, hh_inj⟩ := exists_pullback_fin_standard f hf_inj hf_mE (e.symm ∘ padIdx)
    (Fin.castLE hr_le ∘ e) fun M ↦ by
      change e.symm (padIdx (Fin.castLE hr_le (e M))) = M
      have hp : padIdx (Fin.castLE hr_le (e M)) = e M := by ext; simp [padIdx, (e M).2]
      rw [hp, e.symm_apply_apply]
  exact ⟨⟨r, hr_pos, hr_le, g, hg_inj⟩, ⟨h, hh_inj⟩⟩

/-- Finite-sup/inf `ofFintypeMVChain` form of `simple_widthLe_embedding_standard`, obtained via
`FunctionalMMV.ofFintypeMVChain_unitInterval_eq`. -/
theorem simple_widthLe_embedding_ofFintypeMVChain {A : Type*} [MonadicMVAlgebra A]
    (hS : IsSimpleMonadicMV A) {k : ℕ} (hw : HasWidthLe A k) :
    (∃ (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ k)
      (g : @MonadicMVHom A (FunctionalMMV (Fin r) unitInterval) _
        (FunctionalMMV.ofFintypeMVChain (Fin r) unitInterval FunctionalMMV.isMVChain_unitInterval)),
      Function.Injective g) ∧
    (∃ h : @MonadicMVHom A (FunctionalMMV (Fin k) unitInterval) _
        (FunctionalMMV.ofFintypeMVChain (Fin k) unitInterval FunctionalMMV.isMVChain_unitInterval),
      Function.Injective h) := by
  obtain ⟨⟨r, hr_pos, hr_le, g, hg_inj⟩, ⟨h, hh_inj⟩⟩ := simple_widthLe_embedding_standard hS hw
  let instR :=
    FunctionalMMV.ofFintypeMVChain (Fin r) unitInterval FunctionalMMV.isMVChain_unitInterval
  let instK :=
    FunctionalMMV.ofFintypeMVChain (Fin k) unitInterval FunctionalMMV.isMVChain_unitInterval
  let gFin : @MonadicMVHom A (FunctionalMMV (Fin r) unitInterval) _ instR :=
    { toMVHom := @MonadicMVHom.toMVHom A (StandardFunctionalMMV (Fin r)) _
        (FunctionalMMV.ofUnitInterval (Fin r)) g
      map_mExists' := fun a ↦
        (@MonadicMVHom.map_mExists A (StandardFunctionalMMV (Fin r)) _
          (FunctionalMMV.ofUnitInterval (Fin r)) g a).trans
          ((congrFun (FunctionalMMV.mExists_ofUnitInterval_eq (Fin r)) (g a)).trans
            (congrFun
              (FunctionalMMV.mExists_ofFintypeMVChain_unitInterval_eq (Fin r)).symm (g a)))
      map_mForall' := fun a ↦
        (@MonadicMVHom.map_mForall A (StandardFunctionalMMV (Fin r)) _
          (FunctionalMMV.ofUnitInterval (Fin r)) g a).trans
          ((congrFun (FunctionalMMV.mForall_ofUnitInterval_eq (Fin r)) (g a)).trans
            (congrFun
              (FunctionalMMV.mForall_ofFintypeMVChain_unitInterval_eq (Fin r)).symm (g a))) }
  let hFin : @MonadicMVHom A (FunctionalMMV (Fin k) unitInterval) _ instK :=
    { toMVHom := @MonadicMVHom.toMVHom A (StandardFunctionalMMV (Fin k)) _
        (FunctionalMMV.ofUnitInterval (Fin k)) h
      map_mExists' := fun a ↦
        (@MonadicMVHom.map_mExists A (StandardFunctionalMMV (Fin k)) _
          (FunctionalMMV.ofUnitInterval (Fin k)) h a).trans
          ((congrFun (FunctionalMMV.mExists_ofUnitInterval_eq (Fin k)) (h a)).trans
            (congrFun
              (FunctionalMMV.mExists_ofFintypeMVChain_unitInterval_eq (Fin k)).symm (h a)))
      map_mForall' := fun a ↦
        (@MonadicMVHom.map_mForall A (StandardFunctionalMMV (Fin k)) _
          (FunctionalMMV.ofUnitInterval (Fin k)) h a).trans
          ((congrFun (FunctionalMMV.mForall_ofUnitInterval_eq (Fin k)) (h a)).trans
            (congrFun
              (FunctionalMMV.mForall_ofFintypeMVChain_unitInterval_eq (Fin k)).symm (h a))) }
  exact ⟨⟨r, hr_pos, hr_le, gFin, hg_inj⟩, ⟨hFin, hh_inj⟩⟩

/-- Every simple monadic MV-algebra `A` of exact width `k` has `k ≥ 1` maximal filters and embeds
injectively into `StandardFunctionalMMV (Fin k)`. -/
theorem simple_hasWidth_embedding_standard {A : Type*} [MonadicMVAlgebra A]
    (hS : IsSimpleMonadicMV A) {k : ℕ} (hw : HasWidth A k) :
    1 ≤ k ∧ Finite (MaxMVFilter A) ∧ Nat.card (MaxMVFilter A) = k ∧
      ∃ h : @MonadicMVHom A (StandardFunctionalMMV (Fin k)) _
          (FunctionalMMV.ofUnitInterval (Fin k)),
        Function.Injective h := by
  obtain ⟨hwLe, hwFail⟩ := (hasWidth_iff).mp hw
  have hk_pos : 1 ≤ k := hS.isMonadicFSI.pos_of_hasWidth hw
  obtain ⟨hfin, hcard_le⟩ := card_maxMVFilter_le_of_hasWidthLe hS.isMonadicFSI hwLe
  obtain ⟨⟨r, _, hr_le, g, hg_inj⟩, ⟨h, hh_inj⟩⟩ := simple_widthLe_embedding_standard hS hwLe
  have hcard_eq : Nat.card (MaxMVFilter A) = k := by
    refine le_antisymm hcard_le ?_
    by_contra! hlt
    let _ : Fintype (MaxMVFilter A) := Fintype.ofFinite (MaxMVFilter A)
    let m := Fintype.card (MaxMVFilter A)
    have hmk : m < k := by simpa [m, Nat.card_eq_fintype_card] using hlt
    let e : MaxMVFilter A ≃ Fin m := Fintype.equivFin (MaxMVFilter A)
    obtain ⟨_, f, hf_inj, hf_mE, _⟩ := simple_monadic_embedding_standard hS
    obtain ⟨gm, hgm_inj⟩ :=
      exists_pullback_fin_standard f hf_inj hf_mE e.symm e e.symm_apply_apply
    exact hwFail m hmk
      (@HasWidthLe.of_injective A (StandardFunctionalMMV (Fin m)) _
        (FunctionalMMV.ofUnitInterval (Fin m)) gm hgm_inj m
        (standardFunctionalMMV_fin_hasWidthLe m))
  exact ⟨hk_pos, hfin, hcard_eq, h, hh_inj⟩

end StandardEmbeddings

/-! ### Section 4: Intended-Domain Non-Vacuity Benchmarks -/

section NonVacuity

/-- For every `k : ℕ`, `StandardFunctionalMMV (Fin (k + 1))` equipped with `ofUnitInterval` is a
simple monadic MV-algebra of exact width `k + 1` with exactly `k + 1` maximal filters. -/
theorem standardFunctionalMMV_fin_succ_isSimple_and_hasWidth (k : ℕ) :
    @IsSimpleMonadicMV (StandardFunctionalMMV (Fin (k + 1)))
        (FunctionalMMV.ofUnitInterval (Fin (k + 1))) ∧
      @HasWidth (StandardFunctionalMMV (Fin (k + 1)))
        (FunctionalMMV.ofUnitInterval (Fin (k + 1))) (k + 1) ∧
      Nat.card (MaxMVFilter (StandardFunctionalMMV (Fin (k + 1)))) = k + 1 := by
  let _ : MonadicMVAlgebra (StandardFunctionalMMV (Fin (k + 1))) :=
    FunctionalMMV.ofUnitInterval (Fin (k + 1))
  have hS : IsSimpleMonadicMV (StandardFunctionalMMV (Fin (k + 1))) := by
    rw [isSimpleMonadicMV_iff_isSimple_existsSubalgebra, MVAlgebra.isSimple_iff_isMaximal_bot]
    let φ : MVHom (existsSubalgebra (StandardFunctionalMMV (Fin (k + 1)))) unitInterval :=
      (FunctionalMMV.evalMVHom 0).comp
        (existsSubalgebra (StandardFunctionalMMV (Fin (k + 1)))).subtype
    have hinj : Function.Injective φ := fun c₁ c₂ hc ↦ Subtype.ext (FunctionalMMV.ext fun x ↦ by
      have hconst {g : StandardFunctionalMMV (Fin (k + 1))}
          (hg : g ∈ existsSubalgebra (StandardFunctionalMMV (Fin (k + 1)))) : g x = g 0 := by
        have h := mem_existsSubalgebra_iff_mExists_eq.mp hg
        calc g x = (mExists g) x := congrArg (· x) h.symm
          _ = (mExists g) 0 := by simp
          _ = g 0 := congrArg (· 0) h
      have hφ_eq (c : existsSubalgebra (StandardFunctionalMMV (Fin (k + 1)))) : φ c = c.1 0 := by
        simp [φ]
      rw [hφ_eq c₁, hφ_eq c₂] at hc
      exact (hconst c₁.2).trans (hc.trans (hconst c₂.2).symm))
    exact Ideal.ker_eq_bot_iff_injective φ |>.mpr hinj ▸ MVAlgebra.isMaximal_ker_unitIntervalHom φ
  have hw_fin : @HasWidth (FunctionalMMV (Fin (k + 1)) unitInterval)
      (FunctionalMMV.ofFintypeMVChain (Fin (k + 1)) unitInterval
        FunctionalMMV.isMVChain_unitInterval)
      (k + 1) :=
    (functionalMMV_fin_hasWidth k FunctionalMMV.isMVChain_unitInterval).2
  have hw : @HasWidth (StandardFunctionalMMV (Fin (k + 1)))
      (FunctionalMMV.ofUnitInterval (Fin (k + 1))) (k + 1) := by
    rw [← FunctionalMMV.ofFintypeMVChain_unitInterval_eq (Fin (k + 1))]; exact hw_fin
  let hres :=
    @simple_hasWidth_embedding_standard (StandardFunctionalMMV (Fin (k + 1)))
      (FunctionalMMV.ofUnitInterval (Fin (k + 1))) hS (k + 1) hw
  exact ⟨hS, hw, hres.2.2.1⟩

end NonVacuity

end Papers.arxiv_2408_04757
