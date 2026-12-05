module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "A random walk on the category
   of finite abelian $p$-groups", arXiv:2408.06492v1, https://arxiv.org/abs/2408.06492v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.TransferInstance
public import Papers.arxiv_2408_06492.Defs

/-!
# Short Exact Module Extensions, Baer Equivalence, and Functorial Pullbacks

Genuine short exact sequences of $R$-modules, Baer equivalences, diagram automorphisms, the small
extension-class quotient `ExtClass R N G`, canonical representative sequences, and contravariant
pullbacks from Section 1.4 and Section 2.3 of Nikita Lvov, *A Random Walk on the Category of Finite
Abelian $p$-groups* (`arXiv:2408.06492v1`), proved under standard Lean axioms.

## Main declarations

* **Short exact sequences and diagram automorphisms**:
  `Papers.arxiv_2408_06492.ShortExactExt`,
  `Papers.arxiv_2408_06492.ShortExactExt.quotRangeInjLinearEquiv`,
  `Papers.arxiv_2408_06492.ShortExactEquiv`,
  `Papers.arxiv_2408_06492.ShortExactAuto`.
* **Small Baer extension classes and canonical representatives**:
  `Papers.arxiv_2408_06492.ExtStdCarrier`,
  `Papers.arxiv_2408_06492.StdExtRep`,
  `Papers.arxiv_2408_06492.ExtClass`,
  `Papers.arxiv_2408_06492.ShortExactExt.extClass`,
  `Papers.arxiv_2408_06492.splitShortExact`,
  `Papers.arxiv_2408_06492.extClass_eq_iff`,
  `Papers.arxiv_2408_06492.ExtClass.Carrier`,
  `Papers.arxiv_2408_06492.ExtClass.shortExact`.
* **Contravariant pullback functoriality**:
  `Papers.arxiv_2408_06492.ShortExactExt.pullbackSubmodule`,
  `Papers.arxiv_2408_06492.ShortExactExt.pullbackLinear`,
  `Papers.arxiv_2408_06492.ExtClass.pullback`,
  `Papers.arxiv_2408_06492.ExtClass.pullback_extClass`.

## Source correspondence

Corresponds to `arXiv:2408.06492v1`:
* `\label{sec:charactersandextensions}` and `\label{eqn:exactsequence}` — `ShortExactExt`,
  `ShortExactEquiv`, `ExtClass`, `extClass_eq_iff`, `ExtClass.shortExact`, `ExtClass.pullback`.
* `\label{eqn:philemma}` proof (L2352–2364) — `ShortExactAuto`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_06492

open Function

/-! ### 1. Genuine Short Exact Sequences and Baer Extension Classes -/

section ShortExact

universe uR uN uE uE₁ uE₂ uE₃ uG uG₁ uG₂

/-- A genuine short exact sequence $0 \to N \xrightarrow{\mathrm{inj}} E \xrightarrow{\mathrm{proj}}
G \to 0$ of $R$-modules. -/
structure ShortExactExt (R : Type uR) (N : Type uN) (E : Type uE) (G : Type uG)
    [CommRing R] [AddCommGroup N] [Module R N] [AddCommGroup E] [Module R E]
    [AddCommGroup G] [Module R G] where
  /-- Left injective $R$-linear map $N \to E$. -/
  inj : N →ₗ[R] E
  /-- Right surjective $R$-linear map $E \to G$. -/
  proj : E →ₗ[R] G
  /-- Injectivity of `inj`. -/
  inj_injective : Injective inj
  /-- Surjectivity of `proj`. -/
  proj_surjective : Surjective proj
  /-- Exactness at the middle term $E$: $\mathrm{im}(\mathrm{inj}) = \ker(\mathrm{proj})$. -/
  range_eq_ker : LinearMap.range inj = LinearMap.ker proj

section ShortExactBasic

variable {R : Type uR} {N : Type uN} {E : Type uE} {E₁ : Type uE₁} {E₂ : Type uE₂}
  {E₃ : Type uE₃} {G : Type uG} [CommRing R] [AddCommGroup N] [Module R N]
  [AddCommGroup E] [Module R E] [AddCommGroup E₁] [Module R E₁]
  [AddCommGroup E₂] [Module R E₂] [AddCommGroup E₃] [Module R E₃]
  [AddCommGroup G] [Module R G]

@[simp, grind =]
lemma ShortExactExt.proj_inj (S : ShortExactExt R N E G) (n : N) : S.proj (S.inj n) = 0 := by
  have hn : S.inj n ∈ LinearMap.ker S.proj := S.range_eq_ker ▸ LinearMap.mem_range_self S.inj n
  exact LinearMap.mem_ker.mp hn

@[simp, grind =]
lemma ShortExactExt.proj_comp_inj (S : ShortExactExt R N E G) : S.proj.comp S.inj = 0 := by
  ext n; exact S.proj_inj n

/-- Any middle element in $\ker(\mathrm{proj})$ lies in the image of `inj`. -/
theorem ShortExactExt.exists_inj_of_proj_eq_zero (S : ShortExactExt R N E G) {x : E}
    (hx : S.proj x = 0) : ∃ n : N, S.inj n = x := by
  have hx' : x ∈ LinearMap.range S.inj := S.range_eq_ker.symm ▸ LinearMap.mem_ker.mpr hx
  exact hx'

/-- Canonical $R$-linear isomorphism $(E \mathbin{/\!/} \mathrm{im}(\mathrm{inj})) \simeq_R G$
induced by a short exact sequence. -/
noncomputable def ShortExactExt.quotRangeInjLinearEquiv (S : ShortExactExt R N E G) :
    (E ⧸ LinearMap.range S.inj) ≃ₗ[R] G :=
  (Submodule.quotEquivOfEq _ _ S.range_eq_ker).trans
    (S.proj.quotKerEquivOfSurjective S.proj_surjective)

@[simp, grind =]
lemma ShortExactExt.quotRangeInjLinearEquiv_mk (S : ShortExactExt R N E G) (x : E) :
    S.quotRangeInjLinearEquiv (Submodule.Quotient.mk x) = S.proj x := by rfl

/-- Baer equivalence between two short exact sequences with the same ends $N$ and $G$, given by an
$R$-linear isomorphism of middle terms commuting with the identity on $N$ and $G$. -/
@[ext]
structure ShortExactEquiv (S₁ : ShortExactExt R N E₁ G) (S₂ : ShortExactExt R N E₂ G) where
  /-- Middle $R$-linear isomorphism $E_1 \simeq_R E_2$. -/
  equiv : E₁ ≃ₗ[R] E₂
  /-- Commutativity with the left injections. -/
  comp_inj : equiv.toLinearMap.comp S₁.inj = S₂.inj
  /-- Commutativity with the right projections. -/
  proj_comp : S₂.proj.comp equiv.toLinearMap = S₁.proj

@[simp, grind =]
lemma ShortExactEquiv.equiv_inj {S₁ : ShortExactExt R N E₁ G} {S₂ : ShortExactExt R N E₂ G}
    (e : ShortExactEquiv S₁ S₂) (n : N) : e.equiv (S₁.inj n) = S₂.inj n :=
  LinearMap.congr_fun e.comp_inj n

@[simp, grind =]
lemma ShortExactEquiv.proj_equiv {S₁ : ShortExactExt R N E₁ G} {S₂ : ShortExactExt R N E₂ G}
    (e : ShortExactEquiv S₁ S₂) (x : E₁) : S₂.proj (e.equiv x) = S₁.proj x :=
  LinearMap.congr_fun e.proj_comp x

/-- Reflexive Baer equivalence of a short exact sequence with itself. -/
def ShortExactEquiv.refl (S : ShortExactExt R N E G) : ShortExactEquiv S S where
  equiv := LinearEquiv.refl R E
  comp_inj := by ext; rfl
  proj_comp := by ext; rfl

/-- Symmetric inverse of a Baer equivalence of short exact sequences. -/
def ShortExactEquiv.symm {S₁ : ShortExactExt R N E₁ G} {S₂ : ShortExactExt R N E₂ G}
    (e : ShortExactEquiv S₁ S₂) : ShortExactEquiv S₂ S₁ where
  equiv := e.equiv.symm
  comp_inj := by
    ext n
    exact e.equiv.injective (by simp)
  proj_comp := by
    ext y
    simpa using (e.proj_equiv (e.equiv.symm y)).symm

/-- Transitive composition of Baer equivalences of short exact sequences. -/
def ShortExactEquiv.trans {S₁ : ShortExactExt R N E₁ G} {S₂ : ShortExactExt R N E₂ G}
    {S₃ : ShortExactExt R N E₃ G} (e₁₂ : ShortExactEquiv S₁ S₂) (e₂₃ : ShortExactEquiv S₂ S₃) :
    ShortExactEquiv S₁ S₃ where
  equiv := e₁₂.equiv.trans e₂₃.equiv
  comp_inj := by ext n; simp
  proj_comp := by ext x; simp

/-- Group structure on Baer self-equivalences `ShortExactEquiv S S`. -/
instance instGroupShortExactEquivSelf (S : ShortExactExt R N E G) :
    Group (ShortExactEquiv S S) where
  one := .refl S
  mul e₁ e₂ := e₂.trans e₁
  inv e := e.symm
  mul_assoc _ _ _ := by ext; rfl
  one_mul _ := by ext; rfl
  mul_one _ := by ext; rfl
  inv_mul_cancel e := by ext x; exact e.equiv.symm_apply_apply x

/-- Diagram automorphism of a short exact sequence $0 \to N \xrightarrow{\mathrm{inj}} E
\xrightarrow{\mathrm{proj}} G \to 0$ fixing $N$ pointwise, consisting of automorphisms
`midEquiv : E ≃ₗ[R] E` and `quotEquiv : G ≃ₗ[R] G` making both squares commute. -/
@[ext]
structure ShortExactAuto (S : ShortExactExt R N E G) where
  /-- Automorphism of the middle $R$-module $E$. -/
  midEquiv : E ≃ₗ[R] E
  /-- Induced automorphism of the quotient $R$-module $G$. -/
  quotEquiv : G ≃ₗ[R] G
  /-- Commutativity of the left square with $\mathrm{id}_N$. -/
  comp_inj : midEquiv.toLinearMap.comp S.inj = S.inj
  /-- Commutativity of the right square with `quotEquiv`. -/
  proj_comp : S.proj.comp midEquiv.toLinearMap = quotEquiv.toLinearMap.comp S.proj

@[simp, grind =]
lemma ShortExactAuto.midEquiv_inj {S : ShortExactExt R N E G} (a : ShortExactAuto S) (n : N) :
    a.midEquiv (S.inj n) = S.inj n :=
  LinearMap.congr_fun a.comp_inj n

@[simp, grind =]
lemma ShortExactAuto.proj_midEquiv {S : ShortExactExt R N E G} (a : ShortExactAuto S) (x : E) :
    S.proj (a.midEquiv x) = a.quotEquiv (S.proj x) :=
  LinearMap.congr_fun a.proj_comp x

/-- Group structure on diagram automorphisms `ShortExactAuto S` under composition. -/
instance instGroupShortExactAuto (S : ShortExactExt R N E G) : Group (ShortExactAuto S) where
  one :=
    { midEquiv := LinearEquiv.refl R E
      quotEquiv := LinearEquiv.refl R G
      comp_inj := by ext; rfl
      proj_comp := by ext; rfl }
  mul a b :=
    { midEquiv := b.midEquiv.trans a.midEquiv
      quotEquiv := b.quotEquiv.trans a.quotEquiv
      comp_inj := by ext n; simp
      proj_comp := by ext x; simp }
  inv a :=
    { midEquiv := a.midEquiv.symm
      quotEquiv := a.quotEquiv.symm
      comp_inj := by
        ext n
        exact a.midEquiv.injective (by simp)
      proj_comp := by
        ext x
        apply a.quotEquiv.injective
        simpa using (a.proj_midEquiv (a.midEquiv.symm x)).symm }
  mul_assoc _ _ _ := by ext <;> rfl
  one_mul _ := by ext <;> rfl
  mul_one _ := by ext <;> rfl
  inv_mul_cancel a := by
    ext x
    · exact a.midEquiv.symm_apply_apply x
    · exact a.quotEquiv.symm_apply_apply x

@[simp, grind =]
lemma ShortExactAuto.one_midEquiv (S : ShortExactExt R N E G) :
    (1 : ShortExactAuto S).midEquiv = LinearEquiv.refl R E := by rfl

@[simp, grind =]
lemma ShortExactAuto.one_quotEquiv (S : ShortExactExt R N E G) :
    (1 : ShortExactAuto S).quotEquiv = LinearEquiv.refl R G := by rfl

@[simp, grind =]
lemma ShortExactAuto.mul_midEquiv_apply {S : ShortExactExt R N E G} (a b : ShortExactAuto S)
    (x : E) : (a * b).midEquiv x = a.midEquiv (b.midEquiv x) := by rfl

@[simp, grind =]
lemma ShortExactAuto.mul_quotEquiv_apply {S : ShortExactExt R N E G} (a b : ShortExactAuto S)
    (g : G) : (a * b).quotEquiv g = a.quotEquiv (b.quotEquiv g) := by rfl

end ShortExactBasic

/-! #### Small Baer Extension-Class Quotient `ExtClass R N G` -/

/-- Underlying set wrapper around $N \times G$ without an ambient `AddCommGroup` instance, used as
the standard small carrier for arbitrary $R$-module extensions $0 \to N \to E \to G \to 0$. -/
@[ext]
structure ExtStdCarrier (N : Type uN) (G : Type uG) : Type (max uN uG) where
  /-- Underlying pair in $N \times G$. -/
  toProd : N × G

/-- Standard small representative of a short exact sequence $0 \to N \to E \to G \to 0$ on
`ExtStdCarrier N G` with canonical left injection `n ↦ ⟨(n, 0)⟩` and right projection `p ↦ p.1.2`.
-/
structure StdExtRep (R : Type uR) (N : Type uN) (G : Type uG)
    [CommRing R] [AddCommGroup N] [Module R N] [AddCommGroup G] [Module R G] :
    Type (max uR uN uG) where
  /-- Transferred additive commutative group structure on `ExtStdCarrier N G`. -/
  addCommGroup : AddCommGroup (ExtStdCarrier N G)
  /-- Transferred $R$-module structure on `ExtStdCarrier N G`. -/
  module : @Module R (ExtStdCarrier N G) _ addCommGroup.toAddCommMonoid
  /-- Short exact sequence structure on `ExtStdCarrier N G`. -/
  seq : @ShortExactExt R N (ExtStdCarrier N G) G _ _ _ addCommGroup module _ _
  /-- Normalization of the left injection. -/
  inj_apply : ∀ n : N, (seq.inj n).toProd = (n, 0)
  /-- Normalization of the right projection. -/
  proj_apply : ∀ p : ExtStdCarrier N G, seq.proj p = p.toProd.2

private def stdExtSetoid (R : Type uR) (N : Type uN) (G : Type uG)
    [CommRing R] [AddCommGroup N] [Module R N] [AddCommGroup G] [Module R G] :
    Setoid (StdExtRep R N G) where
  r P₁ P₂ :=
    @Nonempty (@ShortExactEquiv R N (ExtStdCarrier N G) (ExtStdCarrier N G) G _ _ _
      P₁.addCommGroup P₁.module P₂.addCommGroup P₂.module _ _ P₁.seq P₂.seq)
  iseqv :=
    { refl := fun P ↦
        let _ := P.addCommGroup; let _ := P.module
        ⟨ShortExactEquiv.refl P.seq⟩
      symm := fun {P₁ P₂} ⟨e⟩ ↦
        let _ := P₁.addCommGroup; let _ := P₁.module
        let _ := P₂.addCommGroup; let _ := P₂.module
        ⟨@ShortExactEquiv.symm R N (ExtStdCarrier N G) (ExtStdCarrier N G) G _ _ _
          P₁.addCommGroup P₁.module P₂.addCommGroup P₂.module _ _ P₁.seq P₂.seq e⟩
      trans := fun {P₁ P₂ P₃} ⟨e₁₂⟩ ⟨e₂₃⟩ ↦
        let _ := P₁.addCommGroup; let _ := P₁.module
        let _ := P₂.addCommGroup; let _ := P₂.module
        let _ := P₃.addCommGroup; let _ := P₃.module
        ⟨@ShortExactEquiv.trans R N (ExtStdCarrier N G) (ExtStdCarrier N G) (ExtStdCarrier N G) G
          _ _ _ P₁.addCommGroup P₁.module P₂.addCommGroup P₂.module P₃.addCommGroup P₃.module _ _
          P₁.seq P₂.seq P₃.seq e₁₂ e₂₃⟩ }

/-- Small type $\mathrm{Ext}^1_R(G, N)$ of Baer isomorphism classes of short exact $R$-module
sequences $0 \to N \to E \to G \to 0$, realized via module structures on `ExtStdCarrier N G`
modulo `ShortExactEquiv`. -/
def ExtClass (R : Type uR) (N : Type uN) (G : Type uG)
    [CommRing R] [AddCommGroup N] [Module R N] [AddCommGroup G] [Module R G] :
    Type (max uR uN uG) :=
  Quotient (stdExtSetoid R N G)

/-- Split short exact sequence $0 \to N \to N \times G \to G \to 0$ giving the basepoint of
`ExtClass R N G`. -/
def splitShortExact (R : Type uR) (N : Type uN) (G : Type uG)
    [CommRing R] [AddCommGroup N] [Module R N] [AddCommGroup G] [Module R G] :
    ShortExactExt R N (N × G) G where
  inj := LinearMap.inl R N G
  proj := LinearMap.snd R N G
  inj_injective := Prod.mk_left_injective 0
  proj_surjective g := ⟨(0, g), rfl⟩
  range_eq_ker := by
    ext ⟨n, g⟩
    simp [eq_comm]

section ExtClassAPI

variable {R : Type uR} {N : Type uN} {E : Type uE} {E₁ : Type uE₁} {E₂ : Type uE₂}
  {G : Type uG} [CommRing R] [AddCommGroup N] [Module R N]
  [AddCommGroup E] [Module R E] [AddCommGroup E₁] [Module R E₁]
  [AddCommGroup E₂] [Module R E₂] [AddCommGroup G] [Module R G]

private noncomputable def toStdExtRepWithEquiv (S : ShortExactExt R N E G) :
    Σ P : StdExtRep R N G,
      @ShortExactEquiv R N (ExtStdCarrier N G) E G _ _ _ P.addCommGroup P.module _ _ _ _ P.seq S :=
  by
  classical
  let σ : G → E := fun g ↦ if g = 0 then 0 else (S.proj_surjective g).choose
  have hσ0 : σ 0 = 0 := by simp [σ]
  have hσ : ∀ g : G, S.proj (σ g) = g := fun g ↦ by
    by_cases hg : g = 0
    · subst hg; simp [σ]
    · simp only [σ, hg, ↓reduceIte]
      exact (S.proj_surjective g).choose_spec
  have hdiff : ∀ x : E, ∃ n : N, S.inj n = x - σ (S.proj x) := fun x ↦
    S.exists_inj_of_proj_eq_zero (by rw [map_sub, hσ, sub_self])
  let e : ExtStdCarrier N G ≃ E :=
    { toFun := fun p ↦ S.inj p.toProd.1 + σ p.toProd.2
      invFun := fun x ↦ ⟨((hdiff x).choose, S.proj x)⟩
      left_inv := fun ⟨⟨n, g⟩⟩ ↦ by
        have hproj : S.proj (S.inj n + σ g) = g := by rw [map_add, S.proj_inj, zero_add, hσ]
        ext
        · dsimp
          apply S.inj_injective
          rw [(hdiff (S.inj n + σ g)).choose_spec, hproj, add_sub_cancel_right]
        · exact hproj
      right_inv := fun x ↦ by
        dsimp
        rw [(hdiff x).choose_spec, sub_add_cancel] }
  let grp : AddCommGroup (ExtStdCarrier N G) := e.addCommGroup
  let _ : AddCommGroup (ExtStdCarrier N G) := grp
  let mod : Module R (ExtStdCarrier N G) := e.addEquiv.module R
  let _ : Module R (ExtStdCarrier N G) := mod
  let eLin : ExtStdCarrier N G ≃ₗ[R] E := e.addEquiv.linearEquiv R
  have he_apply : ∀ p : ExtStdCarrier N G, eLin p = S.inj p.toProd.1 + σ p.toProd.2 := fun _ ↦ rfl
  have hinj_val : ∀ n : N, (eLin.symm (S.inj n)).toProd = (n, 0) := fun n ↦
    congr_arg ExtStdCarrier.toProd <|
      eLin.injective (by rw [eLin.apply_symm_apply, he_apply, hσ0, add_zero])
  have hproj_val : ∀ p : ExtStdCarrier N G, S.proj (eLin p) = p.toProd.2 := fun p ↦ by
    rw [he_apply, map_add, S.proj_inj, zero_add, hσ]
  let seqP : ShortExactExt R N (ExtStdCarrier N G) G :=
    { inj := eLin.symm.toLinearMap.comp S.inj
      proj := S.proj.comp eLin.toLinearMap
      inj_injective := eLin.symm.injective.comp S.inj_injective
      proj_surjective := S.proj_surjective.comp eLin.surjective
      range_eq_ker := by
        ext p
        simp only [LinearMap.mem_range, LinearMap.mem_ker]
        refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun hp ↦ ?_⟩
        · rw [← hn]
          change S.proj (eLin (eLin.symm (S.inj n))) = 0
          rw [eLin.apply_symm_apply, S.proj_inj]
        · obtain ⟨n, hn⟩ := S.exists_inj_of_proj_eq_zero hp
          exact ⟨n, eLin.injective (by simpa using hn)⟩ }
  refine ⟨⟨grp, mod, seqP, hinj_val, hproj_val⟩,
    { equiv := eLin
      comp_inj := LinearMap.ext fun n ↦ eLin.apply_symm_apply (S.inj n)
      proj_comp := LinearMap.ext fun _ ↦ rfl }⟩

/-- Canonical Baer extension class in `ExtClass R N G` of a short exact sequence `S`. -/
noncomputable def ShortExactExt.extClass (S : ShortExactExt R N E G) : ExtClass R N G :=
  Quotient.mk (stdExtSetoid R N G) (toStdExtRepWithEquiv S).1

/-- Two short exact sequences have the same class in `ExtClass R N G` if and only if they are
Baer-equivalent via `ShortExactEquiv`. -/
theorem extClass_eq_iff (S₁ : ShortExactExt R N E₁ G) (S₂ : ShortExactExt R N E₂ G) :
    S₁.extClass = S₂.extClass ↔ Nonempty (ShortExactEquiv S₁ S₂) := by
  change Quotient.mk _ (toStdExtRepWithEquiv S₁).1 = Quotient.mk _ (toStdExtRepWithEquiv S₂).1 ↔ _
  rw [Quotient.eq]
  let P₁ := (toStdExtRepWithEquiv S₁).1
  let e₁ := (toStdExtRepWithEquiv S₁).2
  let P₂ := (toStdExtRepWithEquiv S₂).1
  let e₂ := (toStdExtRepWithEquiv S₂).2
  refine ⟨fun ⟨e₁₂⟩ ↦ ⟨@ShortExactEquiv.trans R N E₁ (ExtStdCarrier N G) E₂ G _ _ _ _ _
      P₁.addCommGroup P₁.module _ _ _ _ S₁ P₁.seq S₂
      (@ShortExactEquiv.symm R N (ExtStdCarrier N G) E₁ G _ _ _ P₁.addCommGroup P₁.module _ _ _ _
        P₁.seq S₁ e₁)
      (@ShortExactEquiv.trans R N (ExtStdCarrier N G) (ExtStdCarrier N G) E₂ G _ _ _
        P₁.addCommGroup P₁.module P₂.addCommGroup P₂.module _ _ _ _ P₁.seq P₂.seq S₂ e₁₂ e₂)⟩,
    fun ⟨eS⟩ ↦ ⟨@ShortExactEquiv.trans R N (ExtStdCarrier N G) E₁ (ExtStdCarrier N G) G _ _ _
      P₁.addCommGroup P₁.module _ _ P₂.addCommGroup P₂.module _ _ P₁.seq S₁ P₂.seq e₁
      (@ShortExactEquiv.trans R N E₁ E₂ (ExtStdCarrier N G) G _ _ _ _ _ _ _
        P₂.addCommGroup P₂.module _ _ S₁ S₂ P₂.seq eS
        (@ShortExactEquiv.symm R N (ExtStdCarrier N G) E₂ G _ _ _ P₂.addCommGroup P₂.module _ _ _ _
          P₂.seq S₂ e₂))⟩⟩

/-- Canonical middle carrier type attached to an extension class `c : ExtClass R N G`, wrapping
`ExtStdCarrier N G` so its chosen $R$-module structure is synthesized cleanly by typeclass search.
-/
@[ext]
structure ExtClass.Carrier (c : ExtClass R N G) : Type (max uN uG) where
  /-- Underlying standard carrier element. -/
  toStd : ExtStdCarrier N G

/-- Underlying pair in $N \times G$ of an element of `c.Carrier`. -/
def ExtClass.Carrier.toProd {c : ExtClass R N G} (x : c.Carrier) : N × G :=
  x.toStd.toProd

/-- Chosen standard representative attached to `c : ExtClass R N G`. -/
noncomputable def ExtClass.chosenRep (c : ExtClass R N G) : StdExtRep R N G :=
  c.out

/-- Canonical bijection between `c.Carrier` and `ExtStdCarrier N G`. -/
def ExtClass.carrierEquivStd (c : ExtClass R N G) : c.Carrier ≃ ExtStdCarrier N G :=
  ⟨ExtClass.Carrier.toStd, ExtClass.Carrier.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Canonical additive commutative group structure on `c.Carrier`. -/
noncomputable instance ExtClass.instAddCommGroupCarrier (c : ExtClass R N G) :
    AddCommGroup c.Carrier :=
  let _ := (ExtClass.chosenRep c).addCommGroup
  (ExtClass.carrierEquivStd c).addCommGroup

/-- Canonical $R$-module structure on `c.Carrier`. -/
noncomputable instance ExtClass.instModuleCarrier (c : ExtClass R N G) :
    Module R c.Carrier :=
  let _ := (ExtClass.chosenRep c).addCommGroup
  let _ := (ExtClass.chosenRep c).module
  ((ExtClass.carrierEquivStd c).addEquiv).module R

/-- Canonical short exact sequence $0 \to N \to c.\mathrm{Carrier} \to G \to 0$ representing a
given extension class `c : ExtClass R N G`. -/
noncomputable def ExtClass.shortExact (c : ExtClass R N G) :
    ShortExactExt R N c.Carrier G :=
  let P := ExtClass.chosenRep c
  let _ := P.addCommGroup
  let _ := P.module
  let eCarrier : c.Carrier ≃ₗ[R] ExtStdCarrier N G :=
    ((ExtClass.carrierEquivStd c).addEquiv).linearEquiv R
  { inj := eCarrier.symm.toLinearMap.comp P.seq.inj
    proj := P.seq.proj.comp eCarrier.toLinearMap
    inj_injective := eCarrier.symm.injective.comp P.seq.inj_injective
    proj_surjective := P.seq.proj_surjective.comp eCarrier.surjective
    range_eq_ker := by
      ext x
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun hx ↦ ?_⟩
      · rw [← hn]
        change P.seq.proj (eCarrier (eCarrier.symm (P.seq.inj n))) = 0
        rw [eCarrier.apply_symm_apply]
        exact ShortExactExt.proj_inj P.seq n
      · obtain ⟨n, hn⟩ := ShortExactExt.exists_inj_of_proj_eq_zero P.seq hx
        exact ⟨n, eCarrier.injective (by simpa using hn)⟩ }

@[simp, grind =]
lemma ExtClass.toProd_shortExact_inj (c : ExtClass R N G) (n : N) :
    (c.shortExact.inj n).toProd = (n, 0) :=
  (ExtClass.chosenRep c).inj_apply n

@[simp, grind =]
lemma ExtClass.shortExact_proj_apply (c : ExtClass R N G) (x : c.Carrier) :
    c.shortExact.proj x = x.toProd.2 :=
  (ExtClass.chosenRep c).proj_apply x.toStd

/-- The canonical representative `c.shortExact` realizes the extension class `c`. -/
@[simp, grind =]
theorem ExtClass.shortExact_extClass (c : ExtClass R N G) :
    c.shortExact.extClass = c := by
  let P := ExtClass.chosenRep c
  let _ := P.addCommGroup
  let _ := P.module
  let eCarrier : c.Carrier ≃ₗ[R] ExtStdCarrier N G :=
    ((ExtClass.carrierEquivStd c).addEquiv).linearEquiv R
  have hEq : c.shortExact.extClass = (@ShortExactExt.extClass R N (ExtStdCarrier N G) G _ _ _
      P.addCommGroup P.module _ _ P.seq) := by
    rw [@extClass_eq_iff R N c.Carrier (ExtStdCarrier N G) G _ _ _ _ _ P.addCommGroup P.module _ _]
    exact ⟨{ equiv := eCarrier
             comp_inj := LinearMap.ext fun n ↦ eCarrier.apply_symm_apply _
             proj_comp := LinearMap.ext fun _ ↦ rfl }⟩
  rw [hEq]
  let T := @toStdExtRepWithEquiv R N (ExtStdCarrier N G) G _ _ _ P.addCommGroup P.module _ _ P.seq
  exact (@Quotient.sound _ (stdExtSetoid R N G) T.1 P ⟨T.2⟩).trans (Quotient.out_eq c)

end ExtClassAPI

/-- Basepoint `Inhabited` instance on `ExtClass R N G` given by `splitShortExact`. -/
noncomputable instance instInhabitedExtClass (R : Type uR) (N : Type uN) (G : Type uG)
    [CommRing R] [AddCommGroup N] [Module R N] [AddCommGroup G] [Module R G] :
    Inhabited (ExtClass R N G) :=
  ⟨(splitShortExact R N G).extClass⟩

section PullbackLinear

variable {R : Type uR} {N : Type uN} {E : Type uE} {G₁ : Type uG₁} {G₂ : Type uG₂}
  [CommRing R] [AddCommGroup N] [Module R N] [AddCommGroup E] [Module R E]
  [AddCommGroup G₁] [Module R G₁] [AddCommGroup G₂] [Module R G₂]

/-- Submodule $\{ (g_1, y) \in G_1 \times E \mid f(g_1) = \mathrm{proj}(y) \}$ realizing the
pullback of `S` along $f : G_1 \to_R G_2$. -/
def ShortExactExt.pullbackSubmodule (S : ShortExactExt R N E G₂) (f : G₁ →ₗ[R] G₂) :
    Submodule R (G₁ × E) :=
  LinearMap.ker (S.proj.comp (LinearMap.snd R G₁ E) - f.comp (LinearMap.fst R G₁ E))

@[simp, grind =]
lemma ShortExactExt.mem_pullbackSubmodule {S : ShortExactExt R N E G₂} {f : G₁ →ₗ[R] G₂}
    {p : G₁ × E} :
    p ∈ S.pullbackSubmodule f ↔ S.proj p.2 = f p.1 := by
  simp [ShortExactExt.pullbackSubmodule, sub_eq_zero]

/-- Pullback of a short exact sequence `S : ShortExactExt R N E G₂` along an $R$-linear map
$f : G_1 \to_R G_2$. -/
def ShortExactExt.pullbackLinear (S : ShortExactExt R N E G₂) (f : G₁ →ₗ[R] G₂) :
    ShortExactExt R N ↥(S.pullbackSubmodule f) G₁ where
  inj :=
    { toFun := fun n ↦ ⟨(0, S.inj n), by simp⟩
      map_add' := fun a b ↦ Subtype.ext (Prod.ext (add_zero 0).symm (map_add S.inj a b))
      map_smul' := fun r a ↦ Subtype.ext (Prod.ext (smul_zero r).symm (map_smul S.inj r a)) }
  proj := (LinearMap.fst R G₁ E).comp (S.pullbackSubmodule f).subtype
  inj_injective a b hab := S.inj_injective (congr_arg (fun x ↦ x.1.2) hab)
  proj_surjective g₁ := by
    obtain ⟨y, hy⟩ := S.proj_surjective (f g₁)
    exact ⟨⟨(g₁, y), by simp [hy]⟩, rfl⟩
  range_eq_ker := by
    ext ⟨⟨g₁, y⟩, hgy⟩
    rw [ShortExactExt.mem_pullbackSubmodule] at hgy
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun hg0 ↦ ?_⟩
    · exact (congr_arg (fun x ↦ x.1.1) hn).symm
    · change g₁ = 0 at hg0
      subst hg0
      rw [map_zero] at hgy
      obtain ⟨n, hn⟩ := S.exists_inj_of_proj_eq_zero hgy
      exact ⟨n, Subtype.ext (Prod.ext rfl hn)⟩

@[simp, grind =]
lemma ShortExactExt.coe_pullbackLinear_inj (S : ShortExactExt R N E G₂) (f : G₁ →ₗ[R] G₂)
    (n : N) : ((S.pullbackLinear f).inj n : G₁ × E) = (0, S.inj n) := by rfl

@[simp, grind =]
lemma ShortExactExt.pullbackLinear_proj_apply (S : ShortExactExt R N E G₂) (f : G₁ →ₗ[R] G₂)
    (x : ↥(S.pullbackSubmodule f)) : (S.pullbackLinear f).proj x = x.1.1 := by rfl

/-- Contravariant functoriality $\mathrm{Ext}^1_R(f, N) : \mathrm{Ext}^1_R(G_2, N) \to
\mathrm{Ext}^1_R(G_1, N)$ pulling back an extension class along $f : G_1 \to_R G_2$. -/
noncomputable def ExtClass.pullback (f : G₁ →ₗ[R] G₂) (c : ExtClass R N G₂) : ExtClass R N G₁ :=
  (c.shortExact.pullbackLinear f).extClass

/-- Pulling back `S.extClass` along $f$ agrees with `(S.pullbackLinear f).extClass`. -/
@[simp, grind =]
theorem ExtClass.pullback_extClass (S : ShortExactExt R N E G₂) (f : G₁ →ₗ[R] G₂) :
    ExtClass.pullback f S.extClass = (S.pullbackLinear f).extClass := by
  obtain ⟨e⟩ := (extClass_eq_iff S.extClass.shortExact S).mp S.extClass.shortExact_extClass
  rw [ExtClass.pullback, extClass_eq_iff]
  refine ⟨{ equiv :=
              { toFun := fun x ↦ ⟨(x.1.1, e.equiv x.1.2), by
                  have hx := ShortExactExt.mem_pullbackSubmodule.mp x.2
                  rw [ShortExactExt.mem_pullbackSubmodule, e.proj_equiv, hx]⟩
                invFun := fun y ↦ ⟨(y.1.1, e.equiv.symm y.1.2), by
                  have hy := ShortExactExt.mem_pullbackSubmodule.mp y.2
                  rw [ShortExactExt.mem_pullbackSubmodule]
                  change S.extClass.shortExact.proj (e.symm.equiv y.1.2) = f y.1.1
                  rwa [e.symm.proj_equiv]⟩
                left_inv := fun x ↦ Subtype.ext (Prod.ext rfl (e.equiv.symm_apply_apply x.1.2))
                right_inv := fun y ↦ Subtype.ext (Prod.ext rfl (e.equiv.apply_symm_apply y.1.2))
                map_add' := fun x y ↦ Subtype.ext (Prod.ext rfl (map_add e.equiv x.1.2 y.1.2))
                map_smul' := fun r x ↦ Subtype.ext (Prod.ext rfl (map_smul e.equiv r x.1.2)) }
            comp_inj := LinearMap.ext fun n ↦ Subtype.ext (Prod.ext rfl (e.equiv_inj n))
            proj_comp := LinearMap.ext fun _ ↦ rfl }⟩

end PullbackLinear

end ShortExact

end Papers.arxiv_2408_06492
