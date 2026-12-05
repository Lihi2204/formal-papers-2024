module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Golovnev, Zeyu Guo, Pooya Hatami,
   Satyajeet Nagargoje, Chao Yan, "Hilbert Functions and Low-Degree Randomness Extractors",
   arXiv:2405.10277, https://arxiv.org/abs/2405.10277. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10277.DownClosedGrid
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Tight Bounds on the Size of Degree-`d` Closures

Formalizes Section 5 and Section 1.1.1 of Golovnev, Guo, Hatami, Nagargoje, and Yan,
*Hilbert Functions and Low-Degree Randomness Extractors* (`arXiv:2405.10277`):

* Unlabeled Lemma (Section 5): `h_{𝔽_q^n}(d, 𝔽_q) = N(n, d, q - 1)`.
* Theorem 1.4 (`thm:Nie-Wang`, Nie–Wang Theorem 5.6): unconditional self-contained proof that
  `|cl_d(T)| · h_{𝔽_q^n}(d, 𝔽_q) ≤ q^n · |T|`.
* Theorem 5.2 (`thm:tight-bound-cl`) and Theorem 1.5 (`introthm:tight-bound-cl`): tight upper bound
  `|cl_d(T)| ≤ max_{0 ≤ k ≤ q^n : |M_q^n(k)_{≤ d}| ≤ |T|} k` and its piecewise characterization.
* Theorem 5.3 (`thm:closure-tightness`): explicit construction of a size-`m` set `T ⊆ 𝔽_q^n`
  attaining equality in `thm:tight-bound-cl`.
* Corollary 1.6 (`cor:bound-span`): `|T| < N(ℓ, d, q - 1) → |cl_d(T)| < q^ℓ` (and the binary case
  `|T| < \binom{ℓ}{\le d} → |cl_d(T)| < 2^ℓ`).
* Examples 1.7 and 1.8: `N(n, d, 1) = \binom{n}{\le d}` and `N(n, d, δ) = \binom{n + d}{d}` for
  `d ≤ δ`.
-/

public section

namespace Papers.arxiv_2405_10277

open Finset MvPolynomial

/-! ### Basic Properties of Hilbert Functions and Degree-`d` Closures -/

section BasicClosure

variable {F : Type*} [Field F] {n : ℕ}

/-- The affine Hilbert function of a finite set `S` is at most `|S|`. -/
theorem hilbertFunc_le_card (S : Finset (Fin n → F)) (d : ℕ) :
    hilbertFunc (S : Set (Fin n → F)) d ≤ S.card := by
  rw [hilbertFunc_eq_finrank]
  have h1 : Module.finrank F (evalRestrict (S : Set (Fin n → F)) d) ≤
      Module.finrank F (↥(S : Set (Fin n → F)) → F) :=
    Submodule.finrank_le _
  have h2 : Module.finrank F (↥(S : Set (Fin n → F)) → F) = S.card := by
    rw [Module.finrank_fintype_fun_eq_card]
    simp
  omega

/-- The affine Hilbert function is monotone under inclusion of finite sets. -/
theorem hilbertFunc_mono {S₁ S₂ : Finset (Fin n → F)} (h : S₁ ⊆ S₂) (d : ℕ) :
    hilbertFunc (S₁ : Set (Fin n → F)) d ≤ hilbertFunc (S₂ : Set (Fin n → F)) d := by
  rw [hilbertFunc_eq_finrank, hilbertFunc_eq_finrank]
  let res : evalRestrict (S₂ : Set (Fin n → F)) d →ₗ[F] evalRestrict (S₁ : Set (Fin n → F)) d :=
    { toFun := fun g =>
        ⟨fun a => g.1 ⟨a.1, h a.2⟩, by
          obtain ⟨f, hf, hfg⟩ := mem_evalRestrict.mp g.2
          refine mem_evalRestrict.mpr ⟨f, hf, ?_⟩
          ext a
          have := congrFun hfg ⟨a.1, h a.2⟩
          rw [restrictEvalLinearMap_apply] at this ⊢
          exact this⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective res := by
    rintro ⟨g, hg⟩
    obtain ⟨f, hf, rfl⟩ := mem_evalRestrict.mp hg
    refine ⟨⟨restrictEvalLinearMap (S₂ : Set (Fin n → F)) f,
      mem_evalRestrict.mpr ⟨f, hf, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    ext a
    change restrictEvalLinearMap (S₂ : Set (Fin n → F)) f ⟨a.1, h a.2⟩ =
      restrictEvalLinearMap (S₁ : Set (Fin n → F)) f a
    rw [restrictEvalLinearMap_apply, restrictEvalLinearMap_apply]
  exact LinearMap.finrank_le_finrank_of_surjective hsurj

/-- Adding points in the degree-`d` closure of `T` does not change the degree-`d` Hilbert
function. -/
theorem hilbertFunc_eq_of_subset_degClosure {T U : Set (Fin n → F)} {d : ℕ}
    (hTU : T ⊆ U) (hUcl : U ⊆ degClosure d T) :
    hilbertFunc U d = hilbertFunc T d := by
  rw [hilbertFunc_eq_finrank, hilbertFunc_eq_finrank]
  let res : evalRestrict U d →ₗ[F] evalRestrict T d :=
    { toFun := fun g =>
        ⟨fun a => g.1 ⟨a.1, hTU a.2⟩, by
          obtain ⟨f, hf, hfg⟩ := mem_evalRestrict.mp g.2
          refine mem_evalRestrict.mpr ⟨f, hf, ?_⟩
          ext a
          have := congrFun hfg ⟨a.1, hTU a.2⟩
          simpa [restrictEvalLinearMap_apply] using this⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hbij : Function.Bijective res := by
    constructor
    · intro g₁ g₂ heq
      obtain ⟨f₁, hf₁, hg₁⟩ := mem_evalRestrict.mp g₁.2
      obtain ⟨f₂, hf₂, hg₂⟩ := mem_evalRestrict.mp g₂.2
      apply Subtype.ext
      ext ⟨u, hu⟩
      have hdeg : (f₁ - f₂).totalDegree ≤ d :=
        le_trans (MvPolynomial.totalDegree_sub f₁ f₂) (max_le hf₁ hf₂)
      have hT0 : ∀ x ∈ T, MvPolynomial.eval x (f₁ - f₂) = 0 := by
        intro x hx
        rw [map_sub, sub_eq_zero]
        have hval := congrFun (congrArg Subtype.val heq) ⟨x, hx⟩
        have h1 : MvPolynomial.eval x f₁ = g₁.1 ⟨x, hTU hx⟩ := by
          simpa [restrictEvalLinearMap_apply] using congrFun hg₁ ⟨x, hTU hx⟩
        have h2 : MvPolynomial.eval x f₂ = g₂.1 ⟨x, hTU hx⟩ := by
          simpa [restrictEvalLinearMap_apply] using congrFun hg₂ ⟨x, hTU hx⟩
        exact h1.trans (hval.trans h2.symm)
      have hu0 : MvPolynomial.eval u (f₁ - f₂) = 0 :=
        (mem_degClosure.mp (hUcl hu)) (f₁ - f₂) hdeg hT0
      rw [map_sub, sub_eq_zero] at hu0
      have h1 : MvPolynomial.eval u f₁ = g₁.1 ⟨u, hu⟩ := by
        simpa [restrictEvalLinearMap_apply] using congrFun hg₁ ⟨u, hu⟩
      have h2 : MvPolynomial.eval u f₂ = g₂.1 ⟨u, hu⟩ := by
        simpa [restrictEvalLinearMap_apply] using congrFun hg₂ ⟨u, hu⟩
      exact h1.symm.trans (hu0.trans h2)
    · rintro ⟨g, hg⟩
      obtain ⟨f, hf, rfl⟩ := mem_evalRestrict.mp hg
      refine ⟨⟨restrictEvalLinearMap U f, mem_evalRestrict.mpr ⟨f, hf, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      ext a
      simp [res, restrictEvalLinearMap_apply]
  exact (LinearEquiv.ofBijective res hbij).finrank_eq

/-- For any `T ⊆ F^n`, `h_{cl_d(T)}(d, F) = h_T(d, F)`. -/
theorem hilbertFunc_degClosure (T : Set (Fin n → F)) (d : ℕ) :
    hilbertFunc (degClosure d T) d = hilbertFunc T d :=
  hilbertFunc_eq_of_subset_degClosure (subset_degClosure d T) (fun _ hx => hx)

/-- If `T ⊆ S` are finite sets with equal degree-`d` Hilbert functions, then `S ⊆ cl_d(T)`. -/
theorem subset_degClosure_of_hilbertFunc_eq {T S : Finset (Fin n → F)}
    (hTS : T ⊆ S) {d : ℕ}
    (heq : hilbertFunc (S : Set (Fin n → F)) d = hilbertFunc (T : Set (Fin n → F)) d) :
    (S : Set (Fin n → F)) ⊆ degClosure d (T : Set (Fin n → F)) := by
  rw [hilbertFunc_eq_finrank, hilbertFunc_eq_finrank] at heq
  let res : evalRestrict (S : Set (Fin n → F)) d →ₗ[F] evalRestrict (T : Set (Fin n → F)) d :=
    { toFun := fun g =>
        ⟨fun a => g.1 ⟨a.1, hTS a.2⟩, by
          obtain ⟨f, hf, hfg⟩ := mem_evalRestrict.mp g.2
          refine mem_evalRestrict.mpr ⟨f, hf, ?_⟩
          ext a
          have := congrFun hfg ⟨a.1, hTS a.2⟩
          rw [restrictEvalLinearMap_apply] at this ⊢
          exact this⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective res := by
    rintro ⟨g, hg⟩
    obtain ⟨f, hf, rfl⟩ := mem_evalRestrict.mp hg
    refine ⟨⟨restrictEvalLinearMap (S : Set (Fin n → F)) f,
      mem_evalRestrict.mpr ⟨f, hf, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    ext a
    change restrictEvalLinearMap (S : Set (Fin n → F)) f ⟨a.1, hTS a.2⟩ =
      restrictEvalLinearMap (T : Set (Fin n → F)) f a
    rw [restrictEvalLinearMap_apply, restrictEvalLinearMap_apply]
  have hinj : Function.Injective res :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mpr hsurj
  intro a ha
  rw [mem_degClosure]
  intro f hdeg hT0
  have hmem : restrictEvalLinearMap (S : Set (Fin n → F)) f ∈
      evalRestrict (S : Set (Fin n → F)) d :=
    mem_evalRestrict.mpr ⟨f, hdeg, rfl⟩
  have hres0 : res ⟨restrictEvalLinearMap (S : Set (Fin n → F)) f, hmem⟩ = 0 := by
    apply Subtype.ext
    ext ⟨x, hx⟩
    change restrictEvalLinearMap (S : Set (Fin n → F)) f ⟨x, hTS hx⟩ = 0
    rw [restrictEvalLinearMap_apply]
    exact hT0 x hx
  have hf0 : (⟨restrictEvalLinearMap (S : Set (Fin n → F)) f, hmem⟩ :
      evalRestrict (S : Set (Fin n → F)) d) = 0 := hinj (by simpa using hres0)
  have hval := congrFun (congrArg Subtype.val hf0) ⟨a, ha⟩
  change restrictEvalLinearMap (S : Set (Fin n → F)) f ⟨a, ha⟩ = 0 at hval
  rwa [restrictEvalLinearMap_apply] at hval

/-- Monotonicity of degree-`d` closure under inclusion. -/
theorem degClosure_mono {d : ℕ} {T₁ T₂ : Set (Fin n → F)} (h : T₁ ⊆ T₂) :
    degClosure d T₁ ⊆ degClosure d T₂ :=
  fun _ ha => mem_degClosure.mpr fun f hdeg hT₂ =>
    (mem_degClosure.mp ha) f hdeg fun x hx => hT₂ x (h hx)

/-- Translation of polynomials `f(X) ↦ f(X + g)` does not increase total degree. -/
private theorem totalDegree_translate_le (g : Fin n → F) (f : MvPolynomial (Fin n) F) :
    (MvPolynomial.aeval (fun i : Fin n => X i + C (g i)) f).totalDegree ≤ f.totalDegree := by
  have hdeg1 : ∀ i : Fin n, (X i + C (g i) : MvPolynomial (Fin n) F).totalDegree ≤ 1 := by
    intro i
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · exact le_of_eq (MvPolynomial.totalDegree_X i)
    · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1
  have hsum_deg : ∀ (s : Finset (Fin n →₀ ℕ)) (h : (Fin n →₀ ℕ) → MvPolynomial (Fin n) F) (b : ℕ),
      (∀ e ∈ s, (h e).totalDegree ≤ b) → (∑ e ∈ s, h e).totalDegree ≤ b := by
    classical
    intro s h b
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert e s he ih =>
      intro hall
      rw [Finset.sum_insert he]
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (hall e (Finset.mem_insert_self _ _))
          (ih fun e' he' => hall e' (Finset.mem_insert_of_mem he')))
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine hsum_deg f.support _ f.totalDegree fun e he => ?_
  rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    MvPolynomial.smul_eq_C_mul]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  have hprod_deg : ∀ (s : Finset (Fin n)) (h : Fin n → MvPolynomial (Fin n) F),
      (∏ i ∈ s, h i).totalDegree ≤ ∑ i ∈ s, (h i).totalDegree := by
    classical
    intro s h
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)
  have hprod : (e.prod fun i k => (X i + C (g i) : MvPolynomial (Fin n) F) ^ k).totalDegree ≤
      e.sum fun _ k => k := by
    rw [Finsupp.prod, Finsupp.sum]
    refine (hprod_deg e.support _).trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    calc ((X i + C (g i) : MvPolynomial (Fin n) F) ^ e i).totalDegree
        ≤ e i * (X i + C (g i) : MvPolynomial (Fin n) F).totalDegree :=
          MvPolynomial.totalDegree_pow _ _
      _ ≤ e i * 1 := Nat.mul_le_mul_left _ (hdeg1 i)
      _ = e i := Nat.mul_one _
  exact hprod.trans (MvPolynomial.le_totalDegree he)

private theorem eval_aeval_translate (g x : Fin n → F) (f : MvPolynomial (Fin n) F) :
    MvPolynomial.eval x (MvPolynomial.aeval (fun i : Fin n => X i + C (g i)) f) =
      MvPolynomial.eval (x + g) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- The affine Hilbert function is invariant under translation `S ↦ S + g`. -/
theorem hilbertFunc_translate (S : Set (Fin n → F)) (g : Fin n → F) (d : ℕ) :
    hilbertFunc ((fun x => x + g) '' S) d = hilbertFunc S d := by
  let shift : ((fun x => x + g) '' S → F) ≃ₗ[F] (S → F) :=
    { toFun := fun φ a => φ ⟨a.1 + g, ⟨a.1, a.2, rfl⟩⟩
      invFun := fun ψ b => ψ ⟨b.1 - g, by
        obtain ⟨x, hx, hxb⟩ := b.2
        have : b.1 - g = x := by rw [← hxb, add_sub_cancel_right]
        exact this ▸ hx⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun φ => by
        ext ⟨y, x, hx, hxy⟩
        have : y - g = x := by rw [← hxy, add_sub_cancel_right]
        simp [this, hxy]
      right_inv := fun ψ => by
        ext ⟨x, hx⟩
        simp }
  have hmap : Submodule.map shift.toLinearMap (evalRestrict ((fun x => x + g) '' S) d) =
      evalRestrict S d := by
    ext ψ
    simp only [Submodule.mem_map, mem_evalRestrict]
    constructor
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      refine ⟨MvPolynomial.aeval (fun i => X i + C (g i)) f,
        le_trans (totalDegree_translate_le g f) hf, ?_⟩
      ext ⟨x, hx⟩
      change restrictEvalLinearMap S (MvPolynomial.aeval (fun i => X i + C (g i)) f) ⟨x, hx⟩ =
        restrictEvalLinearMap ((fun x => x + g) '' S) f ⟨x + g, ⟨x, hx, rfl⟩⟩
      rw [restrictEvalLinearMap_apply, restrictEvalLinearMap_apply, eval_aeval_translate]
    · rintro ⟨f, hf, rfl⟩
      refine ⟨restrictEvalLinearMap ((fun x => x + g) '' S)
        (MvPolynomial.aeval (fun i => X i + C (-g i)) f),
        ⟨MvPolynomial.aeval (fun i => X i + C (-g i)) f,
          le_trans (totalDegree_translate_le (-g) f) hf, rfl⟩, ?_⟩
      ext ⟨x, hx⟩
      change restrictEvalLinearMap ((fun x => x + g) '' S)
          (MvPolynomial.aeval (fun i => X i + C (-g i)) f) ⟨x + g, ⟨x, hx, rfl⟩⟩ =
        restrictEvalLinearMap S f ⟨x, hx⟩
      rw [restrictEvalLinearMap_apply, restrictEvalLinearMap_apply, eval_aeval_translate]
      have hx_eq : x + g + (-g) = x := by simp
      exact congrArg (fun v => MvPolynomial.eval v f) hx_eq
  rw [hilbertFunc_eq_finrank, hilbertFunc_eq_finrank, ← hmap, LinearEquiv.finrank_map_eq]

end BasicClosure

/-! ### Unlabeled Lemma (Section 5) and Nie–Wang Theorem (`thm:Nie-Wang`) -/

section FiniteFieldClosure

variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

/-- **Unlabeled Lemma (Section 5, `main.tex:1119`)**: over a finite field `F` of size `q`,
`h_{F^n}(d, F) = N(n, d, q - 1)`. -/
theorem hilbertFunc_univ_eq_monomialCount (d : ℕ) :
    hilbertFunc (Set.univ : Set (Fin n → F)) d = monomialCount n d (Fintype.card F - 1) := by
  let eF : Fin (Fintype.card F) ≃ F := (Fintype.equivFin F).symm
  let a : ∀ _ : Fin n, Fin (Fintype.card F) ↪ F := fun _ => eF.toEmbedding
  have hfin : (Finset.univ : Finset (GridFin (fun _ : Fin n => Fintype.card F))).map
      (sigmaGrid a) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp)
  have hdown : IsDownClosed (Finset.univ : Finset (GridFin (fun _ : Fin n => Fintype.card F))) :=
    isDownClosed_iff.mpr fun _ _ _ _ => Finset.mem_univ _
  have h1 := hilbertFunc_sigmaGrid a hdown d
  rw [hfin, Finset.coe_univ] at h1
  rw [h1, monomialCount_eq]
  have hq : Fintype.card F - 1 + 1 = Fintype.card F := Nat.sub_add_cancel Fintype.card_pos
  rw [hq]
  congr 1
  ext x
  simp

/-- **Theorem 1.4 (`thm:Nie-Wang`, Nie–Wang Theorem 5.6)**: for any `T ⊆ F^n` over a finite field
`F` of size `q`, `|cl_d(T)| · h_{F^n}(d, F) ≤ q^n · |T|`. -/
theorem card_degClosure_mul_hilbertFunc_univ_le (T : Finset (Fin n → F)) (d : ℕ) :
    (degClosure d (T : Set (Fin n → F))).ncard *
        hilbertFunc (Set.univ : Set (Fin n → F)) d ≤
      Fintype.card F ^ n * T.card := by
  classical
  set V := evalRestrict (Set.univ : Set (Fin n → F)) d
  let ev : (Fin n → F) → Module.Dual F V := fun a =>
    { toFun := fun g => g.1 ⟨a, trivial⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- The evaluation functionals `ev a` span `Dual F V`.
  have hspan_top : Submodule.span F (Set.range ev) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hdual : Module.finrank F (Module.Dual F V) = Module.finrank F V :=
      Subspace.dual_finrank_eq
    -- The map `V → Dual F (span (range ev))` is injective, giving `finrank V ≤ finrank (span ...)`.
    let Φ : V →ₗ[F] Module.Dual F (Submodule.span F (Set.range ev)) :=
      { toFun := fun g =>
          { toFun := fun φ => φ.1 g
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        map_add' := fun g₁ g₂ => by ext φ; exact map_add φ.1 g₁ g₂
        map_smul' := fun c g => by ext φ; exact map_smul φ.1 c g }
    have hinj : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]
      intro g hg
      apply Subtype.ext
      ext ⟨a, _⟩
      have h0 := congrArg (fun ψ => ψ ⟨ev a, Submodule.subset_span ⟨a, rfl⟩⟩) hg
      exact h0
    have hle1 : Module.finrank F V ≤
        Module.finrank F (Module.Dual F (Submodule.span F (Set.range ev))) :=
      LinearMap.finrank_le_finrank_of_injective hinj
    have hle2 : Module.finrank F (Submodule.span F (Set.range ev)) ≤
        Module.finrank F (Module.Dual F V) := Submodule.finrank_le _
    rw [Subspace.dual_finrank_eq] at hle1
    omega
  -- Extract a basis subset `I ⊆ Fin n → F` of `ev`.
  obtain ⟨Iset, hI_sub, hI_span, hI_lin⟩ :=
    exists_linearIndependent F (Set.range ev)
  have hI_top : Submodule.span F Iset = ⊤ := hI_span.trans hspan_top
  have hI_fin : Iset.Finite := (Set.finite_range ev).subset hI_sub
  have : Fintype Iset := hI_fin.fintype
  choose pt hpt using fun φ : Iset => hI_sub φ.2
  let I : Finset (Fin n → F) := (hI_fin.toFinset).attach.image
    fun φ => pt ⟨φ.1, (Set.Finite.mem_toFinset hI_fin).mp φ.2⟩
  have hI_inj : Function.Injective pt := fun φ₁ φ₂ h =>
    Subtype.ext ((hpt φ₁).symm.trans (congrArg ev h |>.trans (hpt φ₂)))
  have hI_card : I.card = hilbertFunc (Set.univ : Set (Fin n → F)) d := by
    have hrange_top : Submodule.span F (Set.range (Subtype.val : Iset → Module.Dual F V)) = ⊤ := by
      simpa [Subtype.range_coe_subtype] using hI_top
    have hb := Module.Basis.mk hI_lin (le_of_eq hrange_top.symm)
    have hfin := Module.finrank_eq_card_basis hb
    rw [Subspace.dual_finrank_eq] at hfin
    have hI_eq : I.card = Fintype.card Iset := by
      dsimp only [I]
      rw [Finset.card_image_of_injective]
      · rw [Finset.card_attach, Set.Finite.card_toFinset]
      · intro x y h
        have hxy : (⟨x.1, (Set.Finite.mem_toFinset hI_fin).mp x.2⟩ : Iset) =
            ⟨y.1, (Set.Finite.mem_toFinset hI_fin).mp y.2⟩ := hI_inj h
        exact Subtype.ext (congrArg (Subtype.val : Iset → _) hxy)
    rw [hI_eq, ← hfin, hilbertFunc_eq_finrank]
  -- Every function on `I` is realized by `V` (so `h_I(d) = |I|`).
  have hI_hilb : hilbertFunc (I : Set (Fin n → F)) d = I.card := by
    -- The map `V → (I → F)` is surjective because its transpose is injective (`ev` on `I` is LI).
    let resI : V →ₗ[F] (↥(I : Set (Fin n → F)) → F) :=
      { toFun := fun g a => g.1 ⟨a.1, trivial⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hker : LinearMap.ker resI = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro g hg
      have hvan : ∀ φ ∈ Iset, φ g = 0 := by
        intro φ hφ
        have hφ_eq : φ = ev (pt ⟨φ, hφ⟩) := (hpt ⟨φ, hφ⟩).symm
        rw [hφ_eq]
        have haI : pt ⟨φ, hφ⟩ ∈ I := by
          dsimp only [I]
          rw [Finset.mem_image]
          exact ⟨⟨φ, (Set.Finite.mem_toFinset hI_fin).mpr hφ⟩, Finset.mem_attach _ _, rfl⟩
        exact congrFun hg ⟨pt ⟨φ, hφ⟩, haI⟩
      apply Subtype.ext
      ext ⟨a, _⟩
      have ha_mem : ev a ∈ Submodule.span F Iset := hI_top ▸ Submodule.mem_top
      exact Submodule.span_induction (p := fun ψ _ => ψ g = 0) hvan rfl
        (fun _ _ _ _ h₁ h₂ => by simp [h₁, h₂]) (fun c _ _ h₁ => by simp [h₁]) ha_mem
    have hinjI : Function.Injective resI := LinearMap.ker_eq_bot.mp hker
    have hle : hilbertFunc (Set.univ : Set (Fin n → F)) d ≤ hilbertFunc (I : Set (Fin n →
      F)) d := by
      have hrange : LinearMap.range resI = evalRestrict (I : Set (Fin n → F)) d := by
        ext φ
        simp only [LinearMap.mem_range, mem_evalRestrict]
        constructor
        · rintro ⟨⟨g, hg⟩, rfl⟩
          obtain ⟨f, hf, rfl⟩ := mem_evalRestrict.mp hg
          refine ⟨f, hf, funext fun a => ?_⟩
          change restrictEvalLinearMap (I : Set (Fin n → F)) f a =
            restrictEvalLinearMap Set.univ f ⟨a.1, trivial⟩
          rw [restrictEvalLinearMap_apply, restrictEvalLinearMap_apply]
        · rintro ⟨f, hf, rfl⟩
          refine ⟨⟨restrictEvalLinearMap Set.univ f, mem_evalRestrict.mpr ⟨f, hf, rfl⟩⟩,
            funext fun a => ?_⟩
          change restrictEvalLinearMap Set.univ f ⟨a.1, trivial⟩ =
            restrictEvalLinearMap (I : Set (Fin n → F)) f a
          rw [restrictEvalLinearMap_apply, restrictEvalLinearMap_apply]
      rw [hilbertFunc_eq_finrank, hilbertFunc_eq_finrank, ← hrange,
        LinearMap.finrank_range_of_inj hinjI]
    exact le_antisymm (hilbertFunc_le_card I d) (hI_card ▸ hle)
  -- For every translate `I + g` and every subset `W ⊆ I + g`, `h_W(d) = |W|`.
  have hsub_full : ∀ (g : Fin n → F) (W : Finset (Fin n → F)),
      W ⊆ I.image (· + g) → hilbertFunc (W : Set (Fin n → F)) d = W.card := by
    intro g W hW
    have hIg_card : (I.image (· + g)).card = I.card :=
      Finset.card_image_of_injective I (add_left_injective g)
    have hIg_hilb : hilbertFunc ((I.image (· + g) : Finset (Fin n → F)) : Set (Fin n → F)) d =
        (I.image (· + g)).card := by
      have hcoe : ((I.image (· + g) : Finset (Fin n → F)) : Set (Fin n → F)) =
          (fun x => x + g) '' (I : Set (Fin n → F)) := by
        ext x; simp
      rw [hcoe, hilbertFunc_translate, hI_hilb, hIg_card]
    have htop : evalRestrict ((I.image (· + g) : Finset (Fin n → F)) : Set (Fin n → F)) d = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [← hilbertFunc_eq_finrank, hIg_hilb, Module.finrank_fintype_fun_eq_card]
      exact (Fintype.card_coe (I.image (· + g))).symm
    have hW_top : evalRestrict (W : Set (Fin n → F)) d = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro ψ
      let ψ' : ↥((I.image (· + g) : Finset (Fin n → F)) : Set (Fin n → F)) → F :=
        fun a => if ha : a.1 ∈ W then ψ ⟨a.1, ha⟩ else 0
      have hmem : ψ' ∈ evalRestrict ((I.image (· + g) : Finset (Fin n → F)) : Set (Fin n → F)) d :=
        htop.symm ▸ Submodule.mem_top
      obtain ⟨f, hf, hfeq⟩ := mem_evalRestrict.mp hmem
      refine mem_evalRestrict.mpr ⟨f, hf, ?_⟩
      ext ⟨w, hw⟩
      have hval := congrFun hfeq ⟨w, hW hw⟩
      rw [restrictEvalLinearMap_apply] at hval ⊢
      have hψ : ψ' ⟨w, hW hw⟩ = ψ ⟨w, hw⟩ := by simp only [ψ', Finset.mem_coe.mp hw, ↓reduceDIte]
      exact hval.trans hψ
    rw [hilbertFunc_eq_finrank, hW_top, finrank_top, Module.finrank_fintype_fun_eq_card]
    exact Fintype.card_coe W
  -- Double counting `∑ g, |U ∩ (I + g)|` where `U = cl_d(T)`.
  let U : Finset (Fin n → F) := Finset.univ.filter fun a => a ∈ degClosure d (T : Set (Fin n → F))
  have hU_coe : (U : Set (Fin n → F)) = degClosure d (T : Set (Fin n → F)) := by
    ext a; simp [U]
  have hU_ncard : (degClosure d (T : Set (Fin n → F))).ncard = U.card := by
    rw [← hU_coe, Set.ncard_coe_finset]
  have hdouble : ∑ g : Fin n → F, (U ∩ I.image (· + g)).card = U.card * I.card := by
    calc ∑ g : Fin n → F, (U ∩ I.image (· + g)).card
        = ∑ g : Fin n → F, ∑ u ∈ U, if u ∈ I.image (· + g) then 1 else 0 := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
      _ = ∑ u ∈ U, ∑ g : Fin n → F, if u ∈ I.image (· + g) then 1 else 0 := Finset.sum_comm
      _ = ∑ u ∈ U, I.card := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.card_filter]
          refine Finset.card_bij (fun g _ => u - g) ?_ ?_ ?_
          · intro g hg
            obtain ⟨a, haI, hag⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hg).2
            have : u - g = a := by rw [← hag, add_sub_cancel_right]
            exact this ▸ haI
          · intro g₁ _ g₂ _ h
            exact sub_right_injective h
          · intro a haI
            refine ⟨u - a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.mem_image.mpr ⟨a, haI, add_sub_cancel a u⟩⟩, sub_sub_cancel u a⟩
      _ = U.card * I.card := by simp
  have hbound : ∑ g : Fin n → F, (U ∩ I.image (· + g)).card ≤
      Fintype.card F ^ n * T.card := by
    calc ∑ g : Fin n → F, (U ∩ I.image (· + g)).card
        ≤ ∑ _g : Fin n → F, T.card := by
          refine Finset.sum_le_sum fun g _ => ?_
          rw [← hsub_full g (U ∩ I.image (· + g)) Finset.inter_subset_right]
          have h1 := hilbertFunc_mono (Finset.inter_subset_left (s₁ := U)
            (s₂ := I.image (· + g))) d
          rw [hU_coe, hilbertFunc_degClosure] at h1
          exact h1.trans (hilbertFunc_le_card T d)
      _ = Fintype.card (Fin n → F) * T.card := by simp
      _ = Fintype.card F ^ n * T.card := by rw [Fintype.card_pi_const]
  rw [hU_ncard, ← hI_card, ← hdouble]
  exact hbound

/-- Real-valued division form of Nie–Wang's Theorem (`thm:Nie-Wang`, Eq. `eq:Nie-Wang`). -/
theorem card_degClosure_le_nie_wang (T : Finset (Fin n → F)) (d : ℕ) :
    ((degClosure d (T : Set (Fin n → F))).ncard : ℝ) ≤
      (Fintype.card F : ℝ) ^ n / (hilbertFunc (Set.univ : Set (Fin n → F)) d : ℝ) * T.card := by
  have hpos_nat : 0 < hilbertFunc (Set.univ : Set (Fin n → F)) d := by
    rw [hilbertFunc_univ_eq_monomialCount, monomialCount_eq]
    refine Finset.card_pos.mpr ⟨fun _ => ⟨0, Nat.succ_pos _⟩, ?_⟩
    simp [gridWeight_eq_sum]
  have hpos : (0 : ℝ) < hilbertFunc (Set.univ : Set (Fin n → F)) d :=
    Nat.cast_pos.mpr hpos_nat
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  exact_mod_cast card_degClosure_mul_hilbertFunc_univ_le T d

/-! ### Tight Degree-`d` Closure Bound (`thm:tight-bound-cl`, `thm:closure-tightness`,
  `cor:bound-span`) -/

/-- The sharp degree-`d` closure upper bound
`max_{0 ≤ k ≤ q^n : |M_q^n(k)_{≤ d}| ≤ m} k` (Eq. `eq:closure-size`). -/
noncomputable def closureBound (n q d m : ℕ) : ℕ :=
  ((Finset.range (q ^ n + 1)).filter fun k => (weightLe (cubeLexInit n q k) d).card ≤ m).sup id

/-- The equality-constrained maximum `max_{0 ≤ k ≤ q^n : |M_q^n(k)_{≤ d}| = m} k`. -/
noncomputable def closureBoundEq (n q d m : ℕ) : ℕ :=
  ((Finset.range (q ^ n + 1)).filter fun k => (weightLe (cubeLexInit n q k) d).card = m).sup id

private theorem card_cubeGrid (n q : ℕ) :
    Fintype.card (GridFin (fun _ : Fin n => q)) = q ^ n := by
  simp

private theorem card_weightLe_cubeLexInit_zero (n q d : ℕ) :
    (weightLe (cubeLexInit n q 0) d).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have := mem_lexInit.mp (mem_weightLe.mp hx).1
  omega

private theorem card_weightLe_cubeLexInit_pow (n q d : ℕ) (hq : 1 ≤ q) :
    (weightLe (cubeLexInit n q (q ^ n)) d).card = monomialCount n d (q - 1) := by
  have hall : cubeLexInit n q (q ^ n) = Finset.univ := by
    ext x
    simp only [mem_cubeLexInit, Finset.mem_univ, iff_true]
    exact (card_cubeGrid n q) ▸ gridLexRank_lt_card _ x
  rw [hall, monomialCount_eq, Nat.sub_add_cancel hq]
  congr 1
  ext x
  simp

/-- Discrete intermediate value property for `k ↦ |M_q^n(k)_{≤ d}|`. -/
private theorem exists_card_weightLe_cubeLexInit_eq {n q d m : ℕ} (hq : 1 ≤ q)
    (hm : m ≤ monomialCount n d (q - 1)) :
    ∃ k ≤ q ^ n, (weightLe (cubeLexInit n q k) d).card = m := by
  have hgoal : ∀ N : ℕ, m ≤ (weightLe (cubeLexInit n q N) d).card →
      ∃ k ≤ N, (weightLe (cubeLexInit n q k) d).card = m := by
    intro N
    induction N with
    | zero =>
      intro hle
      rw [card_weightLe_cubeLexInit_zero] at hle
      exact ⟨0, le_rfl, by rw [card_weightLe_cubeLexInit_zero]; omega⟩
    | succ N ih =>
      intro hle
      by_cases hN : m ≤ (weightLe (cubeLexInit n q N) d).card
      · obtain ⟨k, hk, hkm⟩ := ih hN
        exact ⟨k, hk.trans (Nat.le_succ N), hkm⟩
      · have hstep : (weightLe (cubeLexInit n q (N + 1)) d).card ≤
            (weightLe (cubeLexInit n q N) d).card + 1 :=
          card_weightLe_lexInit_succ_le (fun _ : Fin n => q) d N
        exact ⟨N + 1, le_rfl, by omega⟩
  exact hgoal (q ^ n) (by rwa [card_weightLe_cubeLexInit_pow n q d hq])

/-- Piecewise equality of Eq. `eq:max-equiv` in Theorem 5.2 (`thm:tight-bound-cl`). -/
theorem closureBound_eq_piecewise {n q d m : ℕ} (hq : 1 ≤ q) :
    closureBound n q d m =
      if m ≤ monomialCount n d (q - 1) then closureBoundEq n q d m else q ^ n := by
  split_ifs with hm
  · apply le_antisymm
    · rw [closureBound, Finset.sup_le_iff]
      intro k hk
      have hk' := Finset.mem_filter.mp hk
      have hk_le : k ≤ q ^ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk'.1)
      rcases eq_or_lt_of_le hk'.2 with heq | hlt
      · exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hk'.1, heq⟩)
      · -- Since `|M_q^n(k)_{≤ d}| < m ≤ |M_q^n(q^n)_{≤ d}|`, there is `k' ≥ k` with value `m`.
        obtain ⟨k', hk'_le, hk'_eq⟩ := exists_card_weightLe_cubeLexInit_eq hq hm
        have hkk' : k ≤ k' := by
          by_contra hgt
          rw [not_le] at hgt
          have hmono := card_weightLe_lexInit_mono (fun _ : Fin n => q) d (le_of_lt hgt)
          change (weightLe (cubeLexInit n q k') d).card ≤
            (weightLe (cubeLexInit n q k) d).card at hmono
          omega
        exact hkk'.trans (Finset.le_sup (f := id)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk'_le), hk'_eq⟩))
    · refine Finset.sup_mono fun k hk => ?_
      have hk' := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨hk'.1, le_of_eq hk'.2⟩
  · apply le_antisymm
    · rw [closureBound, Finset.sup_le_iff]
      intro k hk
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
    · refine Finset.le_sup (f :=
      id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),
        ?_⟩)
      rw [card_weightLe_cubeLexInit_pow n q d hq]
      omega

private theorem closureBound_le_pow (n q d m : ℕ) : closureBound n q d m ≤ q ^ n := by
  rw [closureBound, Finset.sup_le_iff]
  intro k hk
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)

private theorem card_weightLe_cubeLexInit_closureBound_le (n q d m : ℕ) :
    (weightLe (cubeLexInit n q (closureBound n q d m)) d).card ≤ m := by
  have hne : ((Finset.range (q ^ n + 1)).filter fun k =>
      (weightLe (cubeLexInit n q k) d).card ≤ m).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), by
      rw [card_weightLe_cubeLexInit_zero]; exact Nat.zero_le _⟩⟩
  obtain ⟨k, hk_mem, hk_max⟩ := Finset.exists_mem_eq_sup _ hne id
  have hcb : closureBound n q d m = k := hk_max
  rw [hcb]
  exact (Finset.mem_filter.mp hk_mem).2

private theorem le_closureBound_of_card_le {n q d m k : ℕ} (hk : k ≤ q ^ n)
    (hle : (weightLe (cubeLexInit n q k) d).card ≤ m) :
    k ≤ closureBound n q d m :=
  Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), hle⟩)

/-- **Theorem 5.2 (`thm:tight-bound-cl`)**: for any `T ⊆ F^n` over a finite field `F` of size `q`,
`|cl_d(T)| ≤ max_{0 ≤ k ≤ q^n : |M_q^n(k)_{≤ d}| ≤ |T|} k`. -/
theorem card_degClosure_le_closureBound (T : Finset (Fin n → F)) (d : ℕ) :
    (degClosure d (T : Set (Fin n → F))).ncard ≤ closureBound n (Fintype.card F) d T.card := by
  classical
  let U : Finset (Fin n → F) := Finset.univ.filter fun a => a ∈ degClosure d (T : Set (Fin n → F))
  have hU_coe : (U : Set (Fin n → F)) = degClosure d (T : Set (Fin n → F)) := by
    ext a; simp [U]
  rw [← hU_coe, Set.ncard_coe_finset]
  have hU_le_pow : U.card ≤ Fintype.card F ^ n := by
    simpa [Fintype.card_pi_const] using Finset.card_le_univ U
  refine le_closureBound_of_card_le hU_le_pow ?_
  calc (weightLe (cubeLexInit n (Fintype.card F) U.card) d).card
      ≤ hilbertFunc (U : Set (Fin n → F)) d := hilbertFunc_ge_card_weightLe_cubeLexInit U d
    _ = hilbertFunc (T : Set (Fin n → F)) d := by rw [hU_coe, hilbertFunc_degClosure]
    _ ≤ T.card := hilbertFunc_le_card T d

/-- **Theorem 5.3 (`thm:closure-tightness`)** and tightness part of **Theorem 1.5**
(`introthm:tight-bound-cl`): for every `0 ≤ m ≤ q^n`, an explicit construction starting from
`T_0 = σ_A(φ⁻¹(M_q^n(k)_{≤ d}))` yields a set `T ⊆ F^n` of size `m` attaining equality in
`thm:tight-bound-cl`. -/
theorem exists_degClosure_eq_closureBound {m : ℕ} (hm : m ≤ Fintype.card F ^ n) (d : ℕ) :
    ∃ T : Finset (Fin n → F), T.card = m ∧
      (degClosure d (T : Set (Fin n → F))).ncard = closureBound n (Fintype.card F) d m := by
  classical
  set q := Fintype.card F
  have hq : 1 ≤ q := Fintype.card_pos
  set k := closureBound n q d m
  have hk_le : k ≤ q ^ n := closureBound_le_pow n q d m
  let eF : Fin q ≃ F := (Fintype.equivFin F).symm
  let a : ∀ _ : Fin n, Fin q ↪ F := fun _ => eF.toEmbedding
  let S : Finset (Fin n → F) := (cubeLexInit n q k).map (sigmaGrid a)
  let T₀ : Finset (Fin n → F) := (weightLe (cubeLexInit n q k) d).map (sigmaGrid a)
  have hT₀_sub_S : T₀ ⊆ S := Finset.map_subset_map.mpr (fun _ hx => (mem_weightLe.mp hx).1)
  have hT₀_down : IsDownClosed (weightLe (cubeLexInit n q k) d) := by
    rw [isDownClosed_iff]
    intro x y hxy hy
    rw [mem_weightLe] at hy ⊢
    refine ⟨isDownClosed_iff.mp (isDownClosed_lexInit _ k) hxy hy.1, ?_⟩
    rw [gridWeight_eq_sum] at hy ⊢
    exact (Finset.sum_le_sum fun i _ => Fin.le_def.mp (hxy i)).trans hy.2
  have hS_hilb : hilbertFunc (S : Set (Fin n → F)) d = (weightLe (cubeLexInit n q k) d).card :=
    hilbertFunc_sigmaGrid a (isDownClosed_lexInit _ k) d
  have hT₀_hilb : hilbertFunc (T₀ : Set (Fin n → F)) d = (weightLe (cubeLexInit n q k) d).card := by
    rw [hilbertFunc_sigmaGrid a hT₀_down d]
    congr 1
    ext x
    simp
  have hS_sub_cl : (S : Set (Fin n → F)) ⊆ degClosure d (T₀ : Set (Fin n → F)) :=
    subset_degClosure_of_hilbertFunc_eq hT₀_sub_S (hS_hilb.trans hT₀_hilb.symm)
  have hT₀_card : T₀.card = (weightLe (cubeLexInit n q k) d).card := Finset.card_map _
  have hT₀_le_m : T₀.card ≤ m := hT₀_card ▸ card_weightLe_cubeLexInit_closureBound_le n q d m
  -- Pad `T₀` by `m - |T₀|` arbitrary elements from `F^n \ T₀` to get `T` of exact cardinality `m`.
  have hrem : m - T₀.card ≤ (Finset.univ \ T₀).card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T₀)
    have h2 : (Finset.univ : Finset (Fin n → F)).card = q ^ n := by
      simp [q]
    omega
  obtain ⟨P, hP_sub, hP_card⟩ := Finset.exists_subset_card_eq hrem
  let T : Finset (Fin n → F) := T₀ ∪ P
  have hdisj : Disjoint T₀ P :=
    Finset.disjoint_left.mpr fun x hxT hxP => (Finset.mem_sdiff.mp (hP_sub hxP)).2 hxT
  have hT_card : T.card = m := by
    rw [Finset.card_union_of_disjoint hdisj, hP_card]
    omega
  refine ⟨T, hT_card, ?_⟩
  apply le_antisymm
  · have hle := card_degClosure_le_closureBound T d
    rwa [hT_card] at hle
  · have hS_sub_clT : (S : Set (Fin n → F)) ⊆ degClosure d (T : Set (Fin n → F)) :=
      hS_sub_cl.trans (degClosure_mono (Finset.coe_subset.mpr Finset.subset_union_left))
    have hS_card : S.card = k := by
      rw [Finset.card_map, card_cubeLexInit _ _ (by rwa [card_cubeGrid])]
    calc k = S.card := hS_card.symm
      _ = (S : Set (Fin n → F)).ncard := (Set.ncard_coe_finset S).symm
      _ ≤ (degClosure d (T : Set (Fin n → F))).ncard :=
          Set.ncard_le_ncard hS_sub_clT (Set.toFinite _)

/-- **Theorem 1.5 (`introthm:tight-bound-cl`)**: bundled form combining the tight upper bound,
piecewise characterization, and tightness across all `0 ≤ m ≤ q^n`. -/
theorem tight_bound_degClosure_summary (d m : ℕ) (hm : m ≤ Fintype.card F ^ n) :
    (∀ T : Finset (Fin n → F), T.card = m →
        (degClosure d (T : Set (Fin n → F))).ncard ≤ closureBound n (Fintype.card F) d m) ∧
    (closureBound n (Fintype.card F) d m =
        if m ≤ hilbertFunc (Set.univ : Set (Fin n → F)) d
        then closureBoundEq n (Fintype.card F) d m
        else Fintype.card F ^ n) ∧
    (∃ T : Finset (Fin n → F), T.card = m ∧
        (degClosure d (T : Set (Fin n → F))).ncard = closureBound n (Fintype.card F) d m) := by
  refine ⟨fun T hT => hT ▸ card_degClosure_le_closureBound T d, ?_,
    exists_degClosure_eq_closureBound hm d⟩
  rw [hilbertFunc_univ_eq_monomialCount, closureBound_eq_piecewise Fintype.card_pos]

/-- For `ℓ ≤ n` and `q ≥ 1`, `M_q^n(q^ℓ) = 𝒟_q^n(ℓ)` and `|M_q^n(q^ℓ)_{≤ d}| = N(ℓ, d, q - 1)`. -/
theorem card_weightLe_cubeLexInit_pow_eq_monomialCount {n q ℓ d : ℕ} (hq : 1 ≤ q) (hℓ : ℓ ≤ n) :
    (weightLe (cubeLexInit n q (q ^ ℓ)) d).card = monomialCount ℓ d (q - 1) := by
  have hpre_card : (cubePrefix n q ℓ).card = q ^ ℓ := by
    let e : {x : GridFin (fun _ : Fin n => q) // x ∈ cubePrefix n q ℓ} ≃
        GridFin (fun _ : Fin ℓ => q) :=
      { toFun := fun x j => x.1 ⟨n - ℓ + j.val, by omega⟩
        invFun := fun y =>
          ⟨fun i => if hi : i.val < n - ℓ then ⟨0, hq⟩ else y ⟨i.val - (n - ℓ), by omega⟩, by
            rw [mem_cubePrefix]
            intro i hi
            simp [hi]⟩
        left_inv := fun x => by
          apply Subtype.ext
          ext i
          dsimp
          split_ifs with hi
          · exact (mem_cubePrefix.mp x.2 i hi).symm
          · have hidx : (⟨n - ℓ + (i.val - (n - ℓ)), by omega⟩ : Fin n) = i :=
              Fin.ext (by dsimp; omega)
            rw [hidx]
        right_inv := fun y => by
          ext j
          have hnot : ¬ n - ℓ + j.val < n - ℓ := by omega
          simp only [hnot, ↓reduceDIte]
          have hidx : (⟨n - ℓ + j.val - (n - ℓ), by omega⟩ : Fin ℓ) = j :=
            Fin.ext (by dsimp; omega)
          rw [hidx] }
    rw [← Fintype.card_coe, Fintype.card_congr e, card_cubeGrid]
  have heq : cubeLexInit n q (q ^ ℓ) = cubePrefix n q ℓ := by
    refine (Finset.eq_of_subset_of_card_le (cubePrefix_subset_cubeLexInit hq hℓ le_rfl) ?_).symm
    rw [hpre_card, card_cubeLexInit _ _ (by
      rw [card_cubeGrid]; exact Nat.pow_le_pow_right hq hℓ)]
  rw [heq, monomialCount_eq, Nat.sub_add_cancel hq]
  refine Finset.card_bij
    (fun x _ (j : Fin ℓ) => x ⟨n - ℓ + j.val, by omega⟩) ?_ ?_ ?_
  · intro x hx
    rw [mem_weightLe] at hx
    rw [mem_gridWeightLe, gridWeight_eq_sum]
    have hwt : ∑ j : Fin ℓ, (x ⟨n - ℓ + j.val, by omega⟩).val = gridWeight x := by
      rw [gridWeight_eq_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n =>
        i.val < n - ℓ)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < n - ℓ), (x i).val = 0 :=
        Finset.sum_eq_zero fun i hi =>
          mem_cubePrefix.mp hx.1 i (Finset.mem_filter.mp hi).2
      rw [hzero, zero_add]
      refine Finset.sum_bij (fun (j : Fin ℓ) _ => (⟨n - ℓ + j.val, by omega⟩ : Fin n))
        ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      · intro j₁ _ j₂ _ h
        exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      · intro i hi
        have hi' : ¬ i.val < n - ℓ := (Finset.mem_filter.mp hi).2
        exact ⟨⟨i.val - (n - ℓ), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    exact hwt.symm ▸ hx.2
  · intro x hx y hy hxy
    have hx' := mem_cubePrefix.mp (mem_weightLe.mp hx).1
    have hy' := mem_cubePrefix.mp (mem_weightLe.mp hy).1
    ext i
    by_cases hi : i.val < n - ℓ
    · exact (hx' i hi).trans (hy' i hi).symm
    · have hval := congrArg Fin.val (congrFun hxy ⟨i.val - (n - ℓ), by omega⟩)
      have hidx : (⟨n - ℓ + (i.val - (n - ℓ)), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
      dsimp only at hval
      rwa [hidx] at hval
  · intro y hy
    let x : GridFin (fun _ : Fin n => q) := fun i =>
      if hi : i.val < n - ℓ then ⟨0, hq⟩ else y ⟨i.val - (n - ℓ), by omega⟩
    have hx_pre : x ∈ cubePrefix n q ℓ := by
      rw [mem_cubePrefix]
      intro i hi; simp [x, hi]
    have hx_wt : gridWeight x = gridWeight y := by
      rw [gridWeight_eq_sum, gridWeight_eq_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin n => i.val < n - ℓ)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < n - ℓ), (x i).val = 0 :=
        Finset.sum_eq_zero fun i hi => by simp [x, (Finset.mem_filter.mp hi).2]
      rw [hzero, zero_add]
      symm
      refine Finset.sum_bij (fun (j : Fin ℓ) _ => (⟨n - ℓ + j.val, by omega⟩ : Fin n))
        ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      · intro j₁ _ j₂ _ h
        exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      · intro i hi
        have hi' : ¬ i.val < n - ℓ := (Finset.mem_filter.mp hi).2
        exact ⟨⟨i.val - (n - ℓ), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
      · intro j _
        have hnot : ¬ n - ℓ + j.val < n - ℓ := by omega
        simp only [x, hnot, ↓reduceDIte]
        congr 2
        exact Fin.ext (by dsimp; omega)
    refine ⟨x, mem_weightLe.mpr ⟨hx_pre, hx_wt.symm ▸ mem_gridWeightLe.mp hy⟩, ?_⟩
    ext j
    have hnot : ¬ n - ℓ + j.val < n - ℓ := by omega
    simp only [x, hnot, ↓reduceDIte]
    congr 2
    exact Fin.ext (by dsimp; omega)

/-- **Corollary 1.6 (`cor:bound-span`)**: for any `n, d, ℓ : ℕ` and `T ⊆ F^n` over a finite field
`F` of size `q`, if `|T| < N(ℓ, d, q - 1)`, then `|cl_d(T)| < q^ℓ`. -/
theorem card_degClosure_lt_pow {ℓ d : ℕ} {T : Finset (Fin n → F)}
    (hT : T.card < monomialCount ℓ d (Fintype.card F - 1)) :
    (degClosure d (T : Set (Fin n → F))).ncard < Fintype.card F ^ ℓ := by
  by_cases hℓ : ℓ ≤ n
  · by_contra hge
    rw [not_lt] at hge
    have hle := card_degClosure_le_closureBound T d
    have hq_le : Fintype.card F ^ ℓ ≤ closureBound n (Fintype.card F) d T.card := hge.trans hle
    have hmono := card_weightLe_lexInit_mono (fun _ : Fin n => Fintype.card F) d hq_le
    change (weightLe (cubeLexInit n (Fintype.card F) (Fintype.card F ^ ℓ)) d).card ≤
      (weightLe (cubeLexInit n (Fintype.card F) (closureBound n (Fintype.card F) d T.card)) d).card
      at hmono
    rw [card_weightLe_cubeLexInit_pow_eq_monomialCount Fintype.card_pos hℓ] at hmono
    have hcb := card_weightLe_cubeLexInit_closureBound_le n (Fintype.card F) d T.card
    omega
  · have hlt : n < ℓ := Nat.lt_of_not_ge hℓ
    have hq2 : 1 < Fintype.card F := Fintype.one_lt_card
    have hsub : (degClosure d (T : Set (Fin n → F))).ncard ≤ Fintype.card F ^ n := by
      have hle := Set.ncard_le_ncard (Set.subset_univ (degClosure d (T : Set (Fin n → F))))
        (Set.toFinite _)
      simpa [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_pi_const] using hle
    exact lt_of_le_of_lt hsub (Nat.pow_lt_pow_right hq2 hlt)

/-- **Example 1.7 / binary `monomialCount`**: `N(n, d, 1) = \binom{n}{\le d}`. -/
theorem monomialCount_one (n d : ℕ) : monomialCount n d 1 = chooseLe n d := by
  rw [monomialCount_eq]
  have h1 : (gridWeightLe (fun _ : Fin n => 2) d).card =
      (weightLe (cubePrefix n 2 n) d).card := by
    congr 1
    ext x
    simp [mem_cubePrefix]
  rw [h1, card_weightLe_cubePrefix_two le_rfl]

/-- **Corollary 1.6 (`cor:bound-span`, binary case)**: for any `T ⊆ 𝔽_2^n`, if
`|T| < \binom{ℓ}{\le d}`, then `|cl_d(T)| < 2^ℓ`. -/
theorem card_degClosure_lt_two_pow {n ℓ d : ℕ} {T : Finset (Fin n → ZMod 2)}
    (hT : T.card < chooseLe ℓ d) :
    (degClosure d (T : Set (Fin n → ZMod 2))).ncard < 2 ^ ℓ := by
  have h' : T.card < monomialCount ℓ d (Fintype.card (ZMod 2) - 1) := by
    simpa [ZMod.card, monomialCount_one] using hT
  simpa [ZMod.card] using card_degClosure_lt_pow h'

/-- **Example 1.8 / stars-and-bars `monomialCount`**: for `d ≤ δ`,
`N(n, d, δ) = \binom{n + d}{d}`. -/
theorem monomialCount_of_le {n d δ : ℕ} (hd : d ≤ δ) :
    monomialCount n d δ = Nat.choose (n + d) d := by
  induction n generalizing d with
  | zero =>
    rw [monomialCount_eq, Nat.zero_add, Nat.choose_self]
    have huniv : gridWeightLe (fun _ : Fin 0 => δ + 1) d = Finset.univ := by
      ext x
      simp only [mem_gridWeightLe, Finset.mem_univ, gridWeight_eq_sum,
        Finset.univ_eq_empty, Finset.sum_empty, Nat.zero_le]
    rw [huniv, Finset.card_univ, card_cubeGrid, pow_zero]
  | succ n ih =>
    -- Partition `gridWeightLe` on `Fin (n + 1)` by the value `j = x 0 ∈ {0, ..., d}`.
    rw [monomialCount_eq]
    have hpart : (gridWeightLe (fun _ : Fin (n + 1) => δ + 1) d).card =
        ∑ j ∈ Finset.range (d + 1), monomialCount n (d - j) δ := by
      let f : GridFin (fun _ : Fin (n + 1) => δ + 1) → ℕ := fun x => (x 0).val
      have hmaps : ∀ x ∈ gridWeightLe (fun _ : Fin (n + 1) => δ + 1) d,
          f x ∈ Finset.range (d + 1) := by
        intro x hx
        rw [Finset.mem_range, Nat.lt_succ_iff]
        have hle : (x 0).val ≤ gridWeight x := by
          rw [gridWeight_eq_sum]
          exact Finset.single_le_sum (f := fun i => (x i).val)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (n + 1)))
        exact hle.trans (mem_gridWeightLe.mp hx)
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [monomialCount_eq]
      refine Finset.card_bij (fun x _ i => x i.succ) ?_ ?_ ?_
      · intro x hx
        have hx' := Finset.mem_filter.mp hx
        have hwt := mem_gridWeightLe.mp hx'.1
        rw [gridWeight_eq_sum, Fin.sum_univ_succ] at hwt
        have hx0 : (x 0).val = j := hx'.2
        rw [mem_gridWeightLe, gridWeight_eq_sum]
        omega
      · intro x hx y hy hxy
        have hx0 : (x 0).val = j := (Finset.mem_filter.mp hx).2
        have hy0 : (y 0).val = j := (Finset.mem_filter.mp hy).2
        ext i
        refine Fin.cases ?_ (fun k => congrArg Fin.val (congrFun hxy k)) i
        exact hx0.trans hy0.symm
      · intro y hy
        refine ⟨Fin.cons ⟨j, by dsimp; omega⟩ y, Finset.mem_filter.mpr ⟨?_, by simp [f]⟩, ?_⟩
        · rw [mem_gridWeightLe, gridWeight_eq_sum, Fin.sum_univ_succ]
          have hwy : ∑ i : Fin n, (y i).val ≤ d - j := by
            simpa [gridWeight_eq_sum] using mem_gridWeightLe.mp hy
          simp only [Fin.cons_zero, Fin.cons_succ]
          omega
        · ext k; simp
    rw [hpart]
    have hsum : ∑ j ∈ Finset.range (d + 1), monomialCount n (d - j) δ =
        ∑ k ∈ Finset.range (d + 1), Nat.choose (n + k) k := by
      have h1 : ∑ j ∈ Finset.range (d + 1), monomialCount n (d - j) δ =
          ∑ j ∈ Finset.range (d + 1), Nat.choose (n + (d - j)) (d - j) := by
        refine Finset.sum_congr rfl fun j hj => ih (by
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega)
      rw [h1]
      exact Finset.sum_range_reflect (fun k => Nat.choose (n + k) k) (d + 1)
    rw [hsum]
    -- Hockey-stick identity: `∑_{k=0}^d \binom{n + k}{k} = \binom{n + 1 + d}{d}`.
    clear ih hpart hsum hd δ
    induction d with
    | zero => simp
    | succ d ihd =>
      rw [Finset.sum_range_succ, ihd]
      have h1 : n + 1 + (d + 1) = (n + d + 1) + 1 := by omega
      have h2 : n + 1 + d = n + d + 1 := by omega
      have h3 : n + (d + 1) = n + d + 1 := by omega
      rw [h1, h2, h3, Nat.choose_succ_succ (n + d + 1) d, add_comm]

end FiniteFieldClosure

end Papers.arxiv_2405_10277
