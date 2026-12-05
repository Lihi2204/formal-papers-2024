module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clinton Conley, Colin Jahel, Aristotelis
   Panagiotopoulos, "QUASI-INVARIANT MEASURES CONCENTRATING ON COUNTABLE STRUCTURES",
   arXiv:2408.07454, https://arxiv.org/abs/2408.07454, DOI:
   https://doi.org/10.1017/jsl.2025.10133. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07454.Defs

/-!
# Parameterized Language, Bundle $W$, Orbit $Y$, and Equivariant Map $\beta$ (Section 4a)

Formalizes $\mathcal{L}_{\bar{c}}$, bundle $W$, orbit $Y$, and equivariant map
$\beta : Y \to \mathrm{Str}(\mathcal{L}, \mathbb{N})$ (`arXiv:2408.07454`, Section 4).

## Main declarations

- `Papers.arxiv_2408_07454.ComplCarrier`, `Papers.arxiv_2408_07454.ParamLanguage`,
  `Papers.arxiv_2408_07454.paramStructure`,
  `Papers.arxiv_2408_07454.autParamStructureEquiv`,
  `Papers.arxiv_2408_07454.hasNoAlgebraicity_paramStructure`: parameterized signature and
  complement structure preserving finite-absorption no-algebraicity.
- `Papers.arxiv_2408_07454.ParamBundle`, `Papers.arxiv_2408_07454.paramOrbit`,
  `Papers.arxiv_2408_07454.reassembleOnOrbit`,
  `Papers.arxiv_2408_07454.reassembleOnOrbit_smul`,
  `Papers.arxiv_2408_07454.range_reassembleOnOrbit_eq_isoClass`,
  `Papers.arxiv_2408_07454.measurableSet_paramOrbit`,
  `Papers.arxiv_2408_07454.measurable_reassembleOnOrbit`: total parameterized bundle, Borel
  orbit, and continuous equivariant surjective reassembly map onto `M.isoClass`.

## Source correspondence (`main.tex`, `arXiv:2408.07454`)
- Section 4 (`410-423`): `ComplCarrier`, `ParamLanguage`, `spliceTuple`, `patternOf`,
  `outsideTuple`, `paramStructure`, `autParamStructureEquiv`
- Claim 12: `hasNoAlgebraicity_paramStructure`
- Section 4 (`437-445`): `ParamBundle`, `permPushParam`, `paramOrbit`, `reassemble`,
  `reassembleOnOrbit`, `fiberHomeomorph`
- Claim 13–14 (`446-481`): `reassemble_smul`, `reassembleOnOrbit_smul`,
  `image_reassemble_paramOrbit`, `range_reassembleOnOrbit_eq_isoClass`
- Claim 15: `measurableSet_paramOrbit`,
  `instStandardBorelSpaceParamOrbit`, `continuous_reassemble`, `continuous_reassembleOnOrbit`,
  `measurable_reassemble`, `measurable_reassembleOnOrbit`

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2408_07454
open FirstOrder FirstOrder.Language PaperLib.FirstOrder.Language MeasureTheory Set Topology
open scoped PaperLib.FirstOrder.Language.AutGroup
universe u v

/-! ### 1. Parameterized Language and Tuple Splicing -/
section ParamLanguageAndSplicing

/-- Finset of indices `i : Fin n` mapped to the fresh atom (`none`) by a pattern `f`. -/
@[expose] def freePositions {ℓ n : ℕ} {c : Fin ℓ → ℕ}
    (f : Fin n → Option {x : ℕ // x ∈ Set.range c}) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ (f i).isNone
@[simp, grind =] theorem mem_freePositions_iff {ℓ n : ℕ} {c : Fin ℓ → ℕ}
    {f : Fin n → Option {x : ℕ // x ∈ Set.range c}} {i : Fin n} :
    i ∈ freePositions f ↔ f i = none := by simp [freePositions, Option.isNone_iff_eq_none]
/-- Order-preserving enumeration of the free positions `freePositions f`. -/
def freeEnum {ℓ n : ℕ} {c : Fin ℓ → ℕ} (f : Fin n → Option {x : ℕ // x ∈ Set.range c}) :
    Fin (freePositions f).card ≃o freePositions f := (freePositions f).orderIsoOfFin rfl
theorem apply_freeEnum {ℓ n : ℕ} {c : Fin ℓ → ℕ}
    (f : Fin n → Option {x : ℕ // x ∈ Set.range c}) (j : Fin (freePositions f).card) :
    f (freeEnum f j).1 = none := mem_freePositions_iff.mp (freeEnum f j).2
private lemma freeEnum_val_of_freePositions_eq {ℓ₁ ℓ₂ n : ℕ} {c₁ : Fin ℓ₁ → ℕ}
    {c₂ : Fin ℓ₂ → ℕ} {f₁ : Fin n → Option {x : ℕ // x ∈ Set.range c₁}}
    {f₂ : Fin n → Option {x : ℕ // x ∈ Set.range c₂}}
    (h : freePositions f₁ = freePositions f₂) (j : Fin (freePositions f₁).card) :
    (freeEnum f₁ j).1 = (freeEnum f₂ (Fin.cast (by rw [h]) j)).1 :=
  (by rintro _ _ rfl _; rfl : ∀ (S₁ S₂ : Finset (Fin n)) (hs : S₁ = S₂) (j : Fin S₁.card),
    (S₁.orderIsoOfFin rfl j).1 = (S₂.orderIsoOfFin rfl (Fin.cast (by rw [hs]) j)).1) _ _ h j

/-- Complementary carrier `ℕ \ Set.range c` associated with `c : Fin ℓ → ℕ`. -/
abbrev ComplCarrier {ℓ : ℕ} (c : Fin ℓ → ℕ) : Type := {x : ℕ // x ∉ Set.range c}
scoped instance instInfiniteComplCarrier {ℓ : ℕ} (c : Fin ℓ → ℕ) :
    Infinite (ComplCarrier c) := (Set.finite_range c).infinite_compl.to_subtype
/-- Parameterized relational language $\mathcal{L}_{\bar{c}}$ indexed by `R` and patterns `f`. -/
@[expose] def ParamLanguage (L : Language.{u, v}) {ℓ : ℕ} (c : Fin ℓ → ℕ) : Language.{0, v} where
  Functions _ := PEmpty
  Relations k := Σ (n : ℕ) (_ : L.Relations n),
    {f : Fin n → Option {x : ℕ // x ∈ Set.range c} // (freePositions f).card = k}
/-- Construct a `k`-ary relation symbol $R^{\bar{c}}_f$ in `ParamLanguage L c`. -/
abbrev mkParamRel {L : Language.{u, v}} {ℓ n k : ℕ} {c : Fin ℓ → ℕ} (R : L.Relations n)
    (f : Fin n → Option {x : ℕ // x ∈ Set.range c}) (hk : (freePositions f).card = k) :
    (ParamLanguage L c).Relations k := ⟨n, R, f, hk⟩
instance instIsRelationalParamLanguage (L : Language.{u, v}) {ℓ : ℕ} (c : Fin ℓ → ℕ) :
    (ParamLanguage L c).IsRelational := fun _ ↦ inferInstanceAs (IsEmpty PEmpty)
instance instCountableFunctionsParamLanguage (L : Language.{u, v}) {ℓ : ℕ} (c : Fin ℓ → ℕ)
    (k : ℕ) : Countable ((ParamLanguage L c).Functions k) := inferInstanceAs (Countable PEmpty)
instance instCountableRelationsParamLanguage (L : Language.{u, v}) {ℓ : ℕ} (c : Fin ℓ → ℕ)
    [∀ n, Countable (L.Relations n)] (k : ℕ) : Countable ((ParamLanguage L c).Relations k) :=
  inferInstanceAs (Countable (Σ (n : ℕ) (_ : L.Relations n),
    {f : Fin n → Option {x : ℕ // x ∈ Set.range c} // (freePositions f).card = k}))

/-- Splice a parameter pattern `f` with a complementary tuple `a : Fin k → ComplCarrier c`. -/
def spliceTuple {ℓ n k : ℕ} (c : Fin ℓ → ℕ) (f : Fin n → Option {x : ℕ // x ∈ Set.range c})
    (hk : (freePositions f).card = k) (a : Fin k → ComplCarrier c) : Fin n → ℕ := fun i ↦
  if hfi : f i = none then
    (a (Fin.cast hk ((freeEnum f).symm ⟨i, mem_freePositions_iff.mpr hfi⟩))).1
  else ((f i).get (Option.isSome_iff_ne_none.mpr hfi)).1
theorem spliceTuple_def {ℓ n k : ℕ} (c : Fin ℓ → ℕ)
    (f : Fin n → Option {x : ℕ // x ∈ Set.range c}) (hk : (freePositions f).card = k)
    (a : Fin k → ComplCarrier c) : spliceTuple c f hk a = fun i ↦ if hfi : f i = none then
      (a (Fin.cast hk ((freeEnum f).symm ⟨i, mem_freePositions_iff.mpr hfi⟩))).1
    else ((f i).get (Option.isSome_iff_ne_none.mpr hfi)).1 := by rfl
/-- Property (i): at coordinates where `f i = some v`, `spliceTuple c f hk a i = v.1`. -/
@[simp] theorem spliceTuple_apply_some {ℓ n k : ℕ} (c : Fin ℓ → ℕ)
    (f : Fin n → Option {x : ℕ // x ∈ Set.range c}) (hk : (freePositions f).card = k)
    (a : Fin k → ComplCarrier c) {i : Fin n} {v : {x : ℕ // x ∈ Set.range c}}
    (hfi : f i = some v) : spliceTuple c f hk a i = v.1 := by dsimp [spliceTuple]; simp [hfi]
/-- Property (ii): at the `j`-th free coordinate, `spliceTuple c f hk a` equals `(a j).1`. -/
@[simp] theorem spliceTuple_apply_freeEnum {ℓ n k : ℕ} (c : Fin ℓ → ℕ)
    (f : Fin n → Option {x : ℕ // x ∈ Set.range c}) (hk : (freePositions f).card = k)
    (a : Fin k → ComplCarrier c) (j : Fin k) :
    spliceTuple c f hk a (freeEnum f (Fin.cast hk.symm j)).1 = (a j).1 := by
  dsimp [spliceTuple]; simp [apply_freeEnum f _]
theorem spliceTuple_mem_range_iff {ℓ n k : ℕ} (c : Fin ℓ → ℕ)
    (f : Fin n → Option {x : ℕ // x ∈ Set.range c}) (hk : (freePositions f).card = k)
    (a : Fin k → ComplCarrier c) (i : Fin n) :
    spliceTuple c f hk a i ∈ Set.range c ↔ (f i).isSome := by
  rcases hfi : f i with _ | v
  exacts [by simpa [spliceTuple, hfi] using (a _).2,
    (by simp [spliceTuple_apply_some c f hk a hfi, v.2])]

/-- Canonical substitution pattern extracted from `x : Fin n → ℕ` relative to `c : Fin ℓ → ℕ`. -/
noncomputable def patternOf {ℓ n : ℕ} (c : Fin ℓ → ℕ) (x : Fin n → ℕ) :
    Fin n → Option {v : ℕ // v ∈ Set.range c} := by
  classical exact fun i ↦ if hx : x i ∈ Set.range c then some ⟨x i, hx⟩ else none
@[simp] theorem patternOf_apply_mem {ℓ n : ℕ} (c : Fin ℓ → ℕ) (x : Fin n → ℕ) {i : Fin n}
    (hx : x i ∈ Set.range c) : patternOf c x i = some ⟨x i, hx⟩ := by
  classical dsimp [patternOf]; simp only [hx, ↓reduceDIte]
@[simp] theorem patternOf_apply_notMem {ℓ n : ℕ} (c : Fin ℓ → ℕ) (x : Fin n → ℕ) {i : Fin n}
    (hx : x i ∉ Set.range c) : patternOf c x i = none := by
  classical dsimp [patternOf]; simp only [hx, ↓reduceDIte]
theorem patternOf_eq_none_iff {ℓ n : ℕ} (c : Fin ℓ → ℕ) (x : Fin n → ℕ) (i : Fin n) :
    patternOf c x i = none ↔ x i ∉ Set.range c := by
  classical dsimp [patternOf]; split_ifs with hx <;> simp [hx]
/-- Complementary subtuple extracted from `x : Fin n → ℕ` by omitting entries in `Set.range c`. -/
noncomputable def outsideTuple {ℓ n : ℕ} (c : Fin ℓ → ℕ) (x : Fin n → ℕ) :
    Fin (freePositions (patternOf c x)).card → ComplCarrier c := fun j ↦
  ⟨x (freeEnum (patternOf c x) j).1, (patternOf_eq_none_iff c x _).mp (apply_freeEnum _ j)⟩
@[simp] theorem outsideTuple_apply_val {ℓ n : ℕ} (c : Fin ℓ → ℕ) (x : Fin n → ℕ)
    (j : Fin (freePositions (patternOf c x)).card) :
    (outsideTuple c x j).1 = x (freeEnum (patternOf c x) j).1 := by rfl
@[simp] theorem spliceTuple_patternOf_outsideTuple {ℓ n : ℕ} (c : Fin ℓ → ℕ) (x : Fin n → ℕ) :
    spliceTuple c (patternOf c x) rfl (outsideTuple c x) = x := by
  classical funext i; by_cases hx : x i ∈ Set.range c
  · exact spliceTuple_apply_some c _ rfl _ (patternOf_apply_mem c x hx)
  · simpa [Fin.cast_refl] using spliceTuple_apply_freeEnum c (patternOf c x) rfl
      (outsideTuple c x) ((freeEnum _).symm ⟨i, mem_freePositions_iff.mpr
        (patternOf_apply_notMem c x hx)⟩)
@[simp] theorem patternOf_spliceTuple {ℓ n k : ℕ} (c : Fin ℓ → ℕ)
    (f : Fin n → Option {v : ℕ // v ∈ Set.range c}) (hk : (freePositions f).card = k)
    (a : Fin k → ComplCarrier c) : patternOf c (spliceTuple c f hk a) = f := by
  funext i; rcases hfi : f i with _ | v
  · exact patternOf_apply_notMem c _ (by rw [spliceTuple_mem_range_iff, hfi]; simp)
  · rw [patternOf_apply_mem c _ (by rw [spliceTuple_mem_range_iff, hfi]; simp)]
    exact congrArg some (Subtype.ext (spliceTuple_apply_some c f hk a hfi))
theorem outsideTuple_spliceTuple {ℓ n k : ℕ} (c : Fin ℓ → ℕ)
    (f : Fin n → Option {v : ℕ // v ∈ Set.range c}) (hk : (freePositions f).card = k)
    (a : Fin k → ComplCarrier c)
    (j : Fin (freePositions (patternOf c (spliceTuple c f hk a))).card) :
    outsideTuple c (spliceTuple c f hk a) j =
      a (Fin.cast (by rw [patternOf_spliceTuple, hk]) j) := by
  apply Subtype.ext; rw [outsideTuple_apply_val, freeEnum_val_of_freePositions_eq
    (congrArg freePositions (patternOf_spliceTuple c f hk a)) j]
  exact spliceTuple_apply_freeEnum c f hk a (Fin.cast (by rw [patternOf_spliceTuple, hk]) j)
theorem eq_patternOf_of_spliceTuple_eq {ℓ n k : ℕ} {c : Fin ℓ → ℕ}
    {f : Fin n → Option {v : ℕ // v ∈ Set.range c}} {hk : (freePositions f).card = k}
    {a : Fin k → ComplCarrier c} {x : Fin n → ℕ} (h : spliceTuple c f hk a = x) :
    f = patternOf c x := h ▸ (patternOf_spliceTuple c f hk a).symm
theorem existsUnique_spliceTuple {ℓ n : ℕ} (c : Fin ℓ → ℕ) (x : Fin n → ℕ) :
    ∃ (k : ℕ) (f : Fin n → Option {v : ℕ // v ∈ Set.range c})
      (hk : (freePositions f).card = k) (a : Fin k → ComplCarrier c),
      spliceTuple c f hk a = x ∧ ∀ (k' : ℕ) (f' : Fin n → Option {v : ℕ // v ∈ Set.range c})
        (hk' : (freePositions f').card = k') (a' : Fin k' → ComplCarrier c),
        spliceTuple c f' hk' a' = x → ∃ h : k' = k, f' = f ∧ ∀ j, a' j = a (Fin.cast h j) :=
  ⟨_, patternOf c x, rfl, outsideTuple c x, spliceTuple_patternOf_outsideTuple c x, by
    rintro k' f' hk' a' rfl
    exact ⟨by rw [patternOf_spliceTuple, hk'], (patternOf_spliceTuple c f' hk' a').symm,
      fun j ↦ by rw [outsideTuple_spliceTuple]; exact congrArg a' (Fin.ext rfl)⟩⟩
end ParamLanguageAndSplicing

/-! ### 2. Parameterized Structure and Stabilizer Automorphism Isomorphism -/
section ParamStructureAndStabilizer
variable {L : Language.{u, v}}

private noncomputable def mkRelSpace (L : Language.{u, v}) [L.IsRelational] {V : Type*}
    (P : ∀ {n : ℕ}, L.Relations n → (Fin n → V) → Bool) : StructureSpace L V :=
  @StructureSpace.ofStructure L V { funMap := fun f _ ↦ isEmptyElim f, RelMap := (P · · = true) }
private lemma relEval_mkRelSpace (L : Language.{u, v}) [L.IsRelational] {V : Type*}
    (P : ∀ {n : ℕ}, L.Relations n → (Fin n → V) → Bool) {n : ℕ} (R : L.Relations n)
    (x : Fin n → V) : (mkRelSpace L P).relEval R x = P R x := by
  rw [mkRelSpace, @StructureSpace.relEval_ofStructure L V]; cases hb : P R x <;> simp [hb]

/-- Parameterized structure $\mathcal{N}_{\bar{c}}$ on `ComplCarrier c`. -/
noncomputable def paramStructure (N : StructureSpace L ℕ) {ℓ : ℕ} (c : Fin ℓ → ℕ) :
    StructureSpace (ParamLanguage L c) (ComplCarrier c) :=
  mkRelSpace (ParamLanguage L c) fun s a ↦ N.relEval s.2.1 (spliceTuple c s.2.2.1 s.2.2.2 a)
@[simp, grind =] theorem relEval_paramStructure (N : StructureSpace L ℕ) {ℓ k n : ℕ}
    (c : Fin ℓ → ℕ) (R : L.Relations n) (f : Fin n → Option {v : ℕ // v ∈ Set.range c})
    (hk : (freePositions f).card = k) (a : Fin k → ComplCarrier c) :
    (paramStructure N c).relEval (mkParamRel R f hk) a = N.relEval R (spliceTuple c f hk a) :=
  relEval_mkRelSpace _ _ _ _
theorem toStructure_paramStructure_relMap (N : StructureSpace L ℕ) {ℓ k n : ℕ} (c : Fin ℓ → ℕ)
    (R : L.Relations n) (f : Fin n → Option {v : ℕ // v ∈ Set.range c})
    (hk : (freePositions f).card = k) (a : Fin k → ComplCarrier c) :
    @Structure.RelMap (ParamLanguage L c) (ComplCarrier c) (paramStructure N c).toStructure k
      (mkParamRel R f hk) a ↔ @Structure.RelMap L ℕ N.toStructure n R (spliceTuple c f hk a) := by
  simp only [StructureSpace.toStructure_relMap, relEval_paramStructure]
@[fun_prop] theorem continuous_paramStructure (L : Language.{u, v}) {ℓ : ℕ} (c : Fin ℓ → ℕ) :
    Continuous (fun N : StructureSpace L ℕ ↦ paramStructure N c) :=
  StructureSpace.continuous_iff.mpr ⟨fun {k} s a ↦ by
    rcases s with ⟨n, R, f, hk⟩; simpa [relEval_paramStructure] using
      StructureSpace.continuous_relEval R (spliceTuple c f hk a), fun f _ ↦ PEmpty.elim f⟩
@[fun_prop] theorem measurable_paramStructure (L : Language.{u, v}) {ℓ : ℕ} (c : Fin ℓ → ℕ) :
    Measurable (fun N : StructureSpace L ℕ ↦ paramStructure N c) :=
  StructureSpace.measurable_iff.mpr ⟨fun {k} s a ↦ by
    rcases s with ⟨n, R, f, hk⟩; simpa [relEval_paramStructure] using
      StructureSpace.measurable_relEval R (spliceTuple c f hk a), fun f _ ↦ PEmpty.elim f⟩

private noncomputable def extPerm {ℓ : ℕ} (c : Fin ℓ → ℕ)
    (σ : Equiv.Perm (ComplCarrier c)) : Equiv.Perm ℕ := by
  classical exact
    { toFun := fun x ↦ if hx : x ∈ Set.range c then x else (σ ⟨x, hx⟩).1
      invFun := fun x ↦ if hx : x ∈ Set.range c then x else (σ.symm ⟨x, hx⟩).1
      left_inv := fun x ↦ if hx : x ∈ Set.range c then by simp [hx] else by simp [hx, (σ _).2]
      right_inv := fun x ↦
        if hx : x ∈ Set.range c then by simp [hx] else by simp [hx, (σ.symm _).2] }
private lemma extPerm_apply_mem {ℓ : ℕ} (c : Fin ℓ → ℕ) (σ : Equiv.Perm (ComplCarrier c))
    {x : ℕ} (hx : x ∈ Set.range c) : extPerm c σ x = x := by
  classical dsimp [extPerm]; simp only [hx, ↓reduceDIte]
private lemma extPerm_apply_notMem {ℓ : ℕ} (c : Fin ℓ → ℕ) (σ : Equiv.Perm (ComplCarrier c))
    {x : ℕ} (hx : x ∉ Set.range c) : extPerm c σ x = (σ ⟨x, hx⟩).1 := by
  classical dsimp [extPerm]; simp only [hx, ↓reduceDIte]
private lemma extPerm_comp_spliceTuple {ℓ n k : ℕ} (c : Fin ℓ → ℕ)
    (σ : Equiv.Perm (ComplCarrier c)) (f : Fin n → Option {v : ℕ // v ∈ Set.range c})
    (hk : (freePositions f).card = k) (a : Fin k → ComplCarrier c) :
    (extPerm c σ : ℕ → ℕ) ∘ spliceTuple c f hk a = spliceTuple c f hk (σ ∘ a) := by
  funext i; rcases hfi : f i with _ | v
  · let j := Fin.cast hk ((freeEnum f).symm ⟨i, mem_freePositions_iff.mpr hfi⟩)
    have hi : (freeEnum f (Fin.cast hk.symm j)).1 = i := by simp [j]
    simp [hi ▸ spliceTuple_apply_freeEnum c f hk a j,
      hi ▸ spliceTuple_apply_freeEnum c f hk (σ ∘ a) j, extPerm_apply_notMem c σ (a j).2]
  · simp [spliceTuple_apply_some c f hk _ hfi, extPerm_apply_mem c σ v.2]
private def restrictCompl {ℓ : ℕ} (c : Fin ℓ → ℕ) (k : Equiv.Perm ℕ)
    (hk : (k : ℕ → ℕ) ∘ c = c) : Equiv.Perm (ComplCarrier c) where
  toFun x := ⟨k x.1, fun ⟨i, hi⟩ ↦ x.2 ⟨i, k.injective ((congr_fun hk i).trans hi)⟩⟩
  invFun x := ⟨k.symm x.1, fun ⟨i, hi⟩ ↦ x.2 ⟨i,
    ((congr_fun hk i).symm.trans (congrArg k hi)).trans (k.apply_symm_apply x.1)⟩⟩
  left_inv x := Subtype.ext (k.symm_apply_apply x.1)
  right_inv x := Subtype.ext (k.apply_symm_apply x.1)
private lemma extPerm_restrictCompl {ℓ : ℕ} (c : Fin ℓ → ℕ) (k : Equiv.Perm ℕ)
    (hk : (k : ℕ → ℕ) ∘ c = c) : extPerm c (restrictCompl c k hk) = k := by
  ext x; by_cases hx : x ∈ Set.range c
  · rcases hx with ⟨i, rfl⟩; exact (extPerm_apply_mem c _ ⟨i, rfl⟩).trans (congr_fun hk i).symm
  · exact extPerm_apply_notMem c _ hx
private lemma autFixing_comp_self {N : StructureSpace L ℕ} {ℓ : ℕ} {c : Fin ℓ → ℕ}
    (ψ : @autFixingSubgroup L ℕ N.toStructure (Set.range c)) :
    ((@Language.Equiv.toEquiv _ _ _ N.toStructure N.toStructure ψ.1 : Equiv.Perm ℕ) :
      ℕ → ℕ) ∘ c = c := funext fun i ↦ ψ.2 (c i) ⟨i, rfl⟩

/-- Group isomorphism
$\mathrm{Aut}(\mathcal{N}_{\bar{c}}) \simeq^* \mathrm{Aut}(\mathcal{N})_{\bar{c}}$
extending each automorphism on `ComplCarrier c` by the identity on `Set.range c`. -/
noncomputable def autParamStructureEquiv [L.IsRelational] (N : StructureSpace L ℕ) {ℓ : ℕ}
    (c : Fin ℓ → ℕ) :
    (@Language.Equiv (ParamLanguage L c) (ComplCarrier c) (ComplCarrier c)
        (paramStructure N c).toStructure (paramStructure N c).toStructure) ≃*
      @autFixingSubgroup L ℕ N.toStructure (Set.range c) := by
  let _ := N.toStructure; let _ := (paramStructure N c).toStructure
  refine
    { toFun := fun φ ↦ ⟨⟨extPerm c φ.toEquiv, fun f _ ↦ isEmptyElim f, fun {n} R x ↦ by
          have h := φ.map_rel (mkParamRel R (patternOf c x) rfl) (outsideTuple c x)
          change Structure.RelMap (mkParamRel R (patternOf c x) rfl)
            (φ.toEquiv ∘ outsideTuple c x) ↔ _ at h
          rwa [toStructure_paramStructure_relMap, toStructure_paramStructure_relMap,
            ← extPerm_comp_spliceTuple, spliceTuple_patternOf_outsideTuple] at h⟩,
        mem_autFixingSubgroup_iff.mpr fun _ hx ↦ extPerm_apply_mem c _ hx⟩
      invFun := fun ψ ↦ ⟨restrictCompl c ψ.1.toEquiv (autFixing_comp_self ψ),
        fun f _ ↦ PEmpty.elim f, fun {k} ⟨n, R, f, hk⟩ a ↦ by
          have h := ψ.1.map_rel R (spliceTuple c f hk a)
          change Structure.RelMap R (ψ.1.toEquiv ∘ spliceTuple c f hk a) ↔ _ at h
          rwa [← extPerm_restrictCompl c ψ.1.toEquiv (autFixing_comp_self ψ),
            extPerm_comp_spliceTuple, ← toStructure_paramStructure_relMap,
            ← toStructure_paramStructure_relMap] at h⟩
      left_inv := fun φ ↦ Language.Equiv.ext fun x ↦
        Subtype.ext (extPerm_apply_notMem c φ.toEquiv x.2)
      right_inv := fun ψ ↦ Subtype.ext (Language.Equiv.ext fun x ↦ congrArg
        (fun (g : Equiv.Perm ℕ) ↦ g x)
        (extPerm_restrictCompl c ψ.1.toEquiv (autFixing_comp_self ψ)))
      map_mul' := fun φ₁ φ₂ ↦ Subtype.ext (Language.Equiv.ext fun x ↦ by
        change extPerm c (φ₁ * φ₂).toEquiv x = extPerm c φ₁.toEquiv (extPerm c φ₂.toEquiv x)
        by_cases hx : x ∈ Set.range c
        · simp [extPerm_apply_mem, hx]
        · simp [extPerm_apply_notMem, hx, (φ₂.toEquiv ⟨x, hx⟩).2]; rfl) }
@[simp] theorem autParamStructureEquiv_apply_of_mem [L.IsRelational] (N : StructureSpace L ℕ)
    {ℓ : ℕ} (c : Fin ℓ → ℕ) (φ : @Language.Equiv (ParamLanguage L c) (ComplCarrier c)
      (ComplCarrier c) (paramStructure N c).toStructure (paramStructure N c).toStructure)
    {x : ℕ} (hx : x ∈ Set.range c) : (@Language.Equiv.toEquiv _ _ _ N.toStructure N.toStructure
      (autParamStructureEquiv N c φ).1) x = x := extPerm_apply_mem c _ hx
@[simp] theorem autParamStructureEquiv_apply_of_notMem [L.IsRelational] (N : StructureSpace L ℕ)
    {ℓ : ℕ} (c : Fin ℓ → ℕ) (φ : @Language.Equiv (ParamLanguage L c) (ComplCarrier c)
      (ComplCarrier c) (paramStructure N c).toStructure (paramStructure N c).toStructure)
    {x : ℕ} (hx : x ∉ Set.range c) : (@Language.Equiv.toEquiv _ _ _ N.toStructure N.toStructure
      (autParamStructureEquiv N c φ).1) x = ((@Language.Equiv.toEquiv _ _ _
        (paramStructure N c).toStructure (paramStructure N c).toStructure φ) ⟨x, hx⟩).1 :=
  extPerm_apply_notMem c _ hx
@[simp] theorem autParamStructureEquiv_symm_apply_val [L.IsRelational] (N : StructureSpace L ℕ)
    {ℓ : ℕ} (c : Fin ℓ → ℕ) (ψ : @autFixingSubgroup L ℕ N.toStructure (Set.range c))
    (x : ComplCarrier c) : ((@Language.Equiv.toEquiv _ _ _ (paramStructure N c).toStructure
      (paramStructure N c).toStructure ((autParamStructureEquiv N c).symm ψ)) x).1 =
      (@Language.Equiv.toEquiv _ _ _ N.toStructure N.toStructure ψ.1) x.1 := by rfl

/-- **Claim 12:** if `Set.range b` absorbs every tuple algebraic closure
in `M`, then `paramStructure M b` has no algebraicity. -/
theorem hasNoAlgebraicity_paramStructure [L.IsRelational] {M : StructureSpace L ℕ} {ℓ : ℕ}
    {b : Fin ℓ → ℕ} (hb : ∀ {n : ℕ} (a : Fin n → ℕ),
      @tupleAutAcl L ℕ M.toStructure n a ⊆ Set.range a ∪ Set.range b) :
    @HasNoAlgebraicity (ParamLanguage L b) (ComplCarrier b) (paramStructure M b).toStructure := by
  let _ := M.toStructure; let _ := (paramStructure M b).toStructure
  rw [hasNoAlgebraicity_iff_forall_tuple]; intro k a
  refine Set.Subset.antisymm (fun d hd ↦ ?_) subset_autAcl
  rw [mem_tupleAutAcl_iff, mem_autAcl_iff] at hd
  let ab := Fin.append (fun i ↦ (a i).1) b
  have hsub : autOrbit L (Set.range ab) d.1 ⊆ Subtype.val ''
      autOrbit (ParamLanguage L b) (Set.range a) d := by
    rintro _ ⟨ψ, hψ_fix, rfl⟩
    have hψb : ψ ∈ autFixingSubgroup L (Set.range b) := mem_autFixingSubgroup_iff.mpr fun _
      ⟨j, hj⟩ ↦ hj ▸ mem_autFixingSubgroup_iff.mp hψ_fix (b j) ⟨Fin.natAdd k j, by simp [ab]⟩
    let φ := (autParamStructureEquiv M b).symm ⟨ψ, hψb⟩
    have hφa : φ ∈ autFixingSubgroup (ParamLanguage L b) (Set.range a) :=
      mem_autFixingSubgroup_iff.mpr fun _ ⟨i, hi⟩ ↦ Subtype.ext <| hi ▸
        (autParamStructureEquiv_symm_apply_val M b ⟨ψ, hψb⟩ (a i)).trans
          (mem_autFixingSubgroup_iff.mp hψ_fix (a i).1 ⟨Fin.castAdd ℓ i, by simp [ab]⟩)
    exact ⟨φ d, ⟨φ, hφa, rfl⟩,
      (autParamStructureEquiv_symm_apply_val M b ⟨ψ, hψb⟩ d).symm⟩
  rcases hb ab (mem_tupleAutAcl_iff.mpr (mem_autAcl_iff.mpr
      ((hd.image Subtype.val).subset hsub))) with ⟨i, hi⟩ | hb_mem
  · induction i using Fin.addCases with
    | left j => exact ⟨j, Subtype.ext (by simpa [ab] using hi)⟩
    | right j => exact False.elim (d.2 ⟨j, by simpa [ab] using hi⟩)
  · exact False.elim (d.2 hb_mem)
end ParamStructureAndStabilizer

/-! ### 3. Parameterized Bundle $W$, Logic Action, Orbit $Y$, and Map $\beta$ -/
section ParamBundleAndReassemble
variable {L : Language.{u, v}}

/-- Total bundle $W = \Sigma_{\bar{c} \in \mathbb{N}^\ell} \mathrm{Str}(\mathcal{L}_{\bar{c}},
\mathbb{N} \setminus \{\bar{c}\})$. -/
structure ParamBundle (L : Language.{u, v}) (ℓ : ℕ) : Type v where
  /-- Parameter tuple $\bar{c} \in \mathbb{N}^\ell$. -/
  tuple : Fin ℓ → ℕ
  /-- $\mathcal{L}_{\bar{c}}$-structure on $\mathbb{N} \setminus \{\bar{c}\}$. -/
  struct : StructureSpace (ParamLanguage L tuple) (ComplCarrier tuple)
/-- Equivalence between `ParamBundle L ℓ` and its dependent sigma presentation. -/
def paramBundleEquivSigma (L : Language.{u, v}) (ℓ : ℕ) :
    ParamBundle L ℓ ≃ Σ c : Fin ℓ → ℕ, StructureSpace (ParamLanguage L c) (ComplCarrier c) where
  toFun p := ⟨p.1, p.2⟩; invFun q := ⟨q.1, q.2⟩; left_inv _ := rfl; right_inv _ := rfl
private lemma paramBundle_eq_of_eq {ℓ : ℕ} {c₁ c₂ : Fin ℓ → ℕ} (hc : c₁ = c₂)
    (S₁ : StructureSpace (ParamLanguage L c₁) (ComplCarrier c₁))
    (S₂ : StructureSpace (ParamLanguage L c₂) (ComplCarrier c₂))
    (hrel : ∀ {k n : ℕ} (R : L.Relations n) (f₁ : Fin n → Option {v : ℕ // v ∈ Set.range c₁})
      (f₂ : Fin n → Option {v : ℕ // v ∈ Set.range c₂}) (hk₁ : (freePositions f₁).card = k)
      (hk₂ : (freePositions f₂).card = k) (a₁ : Fin k → ComplCarrier c₁)
      (a₂ : Fin k → ComplCarrier c₂),
      (∀ i, Option.map Subtype.val (f₁ i) = Option.map Subtype.val (f₂ i)) →
      (∀ j, (a₁ j).1 = (a₂ j).1) →
      S₁.relEval (mkParamRel R f₁ hk₁) a₁ = S₂.relEval (mkParamRel R f₂ hk₂) a₂) :
    (⟨c₁, S₁⟩ : ParamBundle L ℓ) = ⟨c₂, S₂⟩ := by
  subst hc; congr 1; refine StructureSpace.ext (fun {k} s a ↦ ?_) (fun {k} f _ ↦ PEmpty.elim f)
  rcases s with ⟨n, R, f, hk⟩; exact hrel R f f hk hk a a (fun _ ↦ rfl) (fun _ ↦ rfl)
instance instTopologicalSpaceParamBundle (L : Language.{u, v}) (ℓ : ℕ) :
    TopologicalSpace (ParamBundle L ℓ) := .induced (paramBundleEquivSigma L ℓ) inferInstance
/-- Homeomorphism between `ParamBundle L ℓ` and its dependent sigma presentation. -/
def paramBundleHomeomorphSigma (L : Language.{u, v}) (ℓ : ℕ) :
    ParamBundle L ℓ ≃ₜ Σ c : Fin ℓ → ℕ, StructureSpace (ParamLanguage L c) (ComplCarrier c) where
  toEquiv := paramBundleEquivSigma L ℓ; continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id
instance instT2SpaceParamBundle (L : Language.{u, v}) (ℓ : ℕ) : T2Space (ParamBundle L ℓ) :=
  (paramBundleHomeomorphSigma L ℓ).isEmbedding.t2Space
instance instSecondCountableParamBundle (L : Language.{u, v}) (ℓ : ℕ)
    [∀ n, Countable (L.Relations n)] : SecondCountableTopology (ParamBundle L ℓ) :=
  (paramBundleHomeomorphSigma L ℓ).isEmbedding.secondCountableTopology
instance instPolishSpaceParamBundle (L : Language.{u, v}) (ℓ : ℕ)
    [∀ n, Countable (L.Relations n)] : PolishSpace (ParamBundle L ℓ) :=
  (paramBundleHomeomorphSigma L ℓ).isClosedEmbedding.polishSpace
private lemma isOpenEmbedding_paramBundleMk {ℓ : ℕ} (c : Fin ℓ → ℕ) :
    Topology.IsOpenEmbedding (ParamBundle.mk (L := L) c) :=
  (paramBundleHomeomorphSigma L ℓ).symm.isOpenEmbedding.comp (@Topology.IsOpenEmbedding.sigmaMk
    (Fin ℓ → ℕ) (fun d ↦ StructureSpace (ParamLanguage L d) (ComplCarrier d)) _ c)
instance instMeasurableSpaceParamBundle (L : Language.{u, v}) (ℓ : ℕ) :
    MeasurableSpace (ParamBundle L ℓ) := .comap (paramBundleEquivSigma L ℓ) inferInstance
private lemma measurableSet_paramBundle_iff {ℓ : ℕ} {s : Set (ParamBundle L ℓ)} :
    MeasurableSet s ↔ ∀ c : Fin ℓ → ℕ, MeasurableSet (ParamBundle.mk c ⁻¹' s) := by
  change @MeasurableSet _ (MeasurableSpace.comap (paramBundleEquivSigma L ℓ) inferInstance) s ↔ _
  refine ⟨fun ⟨t, ht, hts⟩ c ↦ ?_, fun hs ↦ ⟨(paramBundleEquivSigma L ℓ).symm ⁻¹' s,
    MeasurableSpace.measurableSet_iInf.mpr hs, by ext ⟨_, _⟩; simp⟩⟩
  have htc := MeasurableSpace.measurableSet_iInf.mp ht c; rwa [← hts, Set.preimage_preimage]
private lemma measurable_of_paramBundle {ℓ : ℕ} {α : Type*} [MeasurableSpace α]
    {f : ParamBundle L ℓ → α} (hf : ∀ c : Fin ℓ → ℕ,
      Measurable fun N' : StructureSpace (ParamLanguage L c) (ComplCarrier c) ↦ f ⟨c, N'⟩) :
    Measurable f := fun _ hs ↦ measurableSet_paramBundle_iff.mpr fun c ↦ hf c hs
instance instBorelSpaceParamBundle (L : Language.{u, v}) (ℓ : ℕ)
    [∀ n, Countable (L.Relations n)] : BorelSpace (ParamBundle L ℓ) := by
  refine ⟨le_antisymm (fun s hs ↦ ?_) (MeasurableSpace.generateFrom_le fun s hs ↦
    measurableSet_paramBundle_iff.mpr fun c ↦
      (hs.preimage (isOpenEmbedding_paramBundleMk c).continuous).measurableSet)⟩
  rw [show s = ⋃ c : Fin ℓ → ℕ, ParamBundle.mk c '' (ParamBundle.mk c ⁻¹' s) by
    ext ⟨c, N'⟩; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_preimage]
    exact ⟨fun h ↦ ⟨c, N', h, rfl⟩, fun ⟨_, _, hx, hdx⟩ ↦ hdx ▸ hx⟩]
  have himg (c : Fin ℓ → ℕ) : @MeasurableSet (ParamBundle L ℓ) (borel _)
      (ParamBundle.mk c '' (ParamBundle.mk c ⁻¹' s)) := by
    let α := StructureSpace (ParamLanguage L c) (ComplCarrier c)
    let emb : @MeasurableEmbedding α (ParamBundle L ℓ) inferInstance (borel _)
        (ParamBundle.mk (L := L) c) :=
      @Topology.IsOpenEmbedding.measurableEmbedding α (ParamBundle L ℓ) inferInstance
        inferInstance inferInstance inferInstance (borel _)
        (@BorelSpace.mk (ParamBundle L ℓ) _ (borel _) rfl)
        (ParamBundle.mk (L := L) c) (isOpenEmbedding_paramBundleMk c)
    exact (@MeasurableEmbedding.measurableSet_image α (ParamBundle L ℓ) (ParamBundle.mk c ⁻¹' s)
      inferInstance (borel _) (ParamBundle.mk (L := L) c) emb).mpr
      (measurableSet_paramBundle_iff.mp hs c)
  exact @MeasurableSet.iUnion (ParamBundle L ℓ) (Fin ℓ → ℕ) (borel _) _ _ himg
instance instStandardBorelSpaceParamBundle (L : Language.{u, v}) (ℓ : ℕ)
    [∀ n, Countable (L.Relations n)] : StandardBorelSpace (ParamBundle L ℓ) := inferInstance

/-- Bijection `ComplCarrier c ≃ ComplCarrier (g ∘ c)` induced by `g : Equiv.Perm ℕ`. -/
def permComplEquiv (g : Equiv.Perm ℕ) {ℓ : ℕ} (c : Fin ℓ → ℕ) :
    ComplCarrier c ≃ ComplCarrier (g ∘ c) where
  toFun x := ⟨g x.1, fun ⟨i, hi⟩ ↦ x.2 ⟨i, g.injective hi⟩⟩
  invFun y := ⟨g.symm y.1, fun ⟨i, hi⟩ ↦ y.2 ⟨i, by simpa using congrArg g hi⟩⟩
  left_inv x := Subtype.ext (g.symm_apply_apply x.1)
  right_inv y := Subtype.ext (g.apply_symm_apply y.1)
@[simp] theorem permComplEquiv_apply_val (g : Equiv.Perm ℕ) {ℓ : ℕ} (c : Fin ℓ → ℕ)
    (x : ComplCarrier c) : (permComplEquiv g c x).1 = g x.1 := by rfl
@[simp] theorem permComplEquiv_symm_apply_val (g : Equiv.Perm ℕ) {ℓ : ℕ} (c : Fin ℓ → ℕ)
    (y : ComplCarrier (g ∘ c)) : ((permComplEquiv g c).symm y).1 = g.symm y.1 := by rfl
/-- Bijection between parameter patterns over `c` and over `g ∘ c`. -/
def permRangeEquiv (g : Equiv.Perm ℕ) {ℓ : ℕ} (c : Fin ℓ → ℕ) :
    {v : ℕ // v ∈ Set.range c} ≃ {v : ℕ // v ∈ Set.range (g ∘ c)} where
  toFun v := ⟨g v.1, by rcases v.2 with ⟨i, hi⟩; exact ⟨i, by simp [hi]⟩⟩
  invFun w := ⟨g.symm w.1, by rcases w.2 with ⟨i, hi⟩; exact ⟨i, g.injective (by simpa using hi)⟩⟩
  left_inv v := Subtype.ext (g.symm_apply_apply v.1)
  right_inv w := Subtype.ext (g.apply_symm_apply w.1)
/-- Induced bijection on `Option {v : ℕ // v ∈ Set.range c}` fixing `none` (fresh atom $z$). -/
def permOptEquiv (g : Equiv.Perm ℕ) {ℓ : ℕ} (c : Fin ℓ → ℕ) :
    Option {v : ℕ // v ∈ Set.range c} ≃ Option {v : ℕ // v ∈ Set.range (g ∘ c)} :=
  _root_.Equiv.optionCongr (permRangeEquiv g c)
@[simp] private lemma permOptEquiv_symm_none (g : Equiv.Perm ℕ) {ℓ : ℕ} (c : Fin ℓ → ℕ) :
    (permOptEquiv g c).symm none = none := by rfl
@[simp] private lemma permOptEquiv_symm_some (g : Equiv.Perm ℕ) {ℓ : ℕ} (c : Fin ℓ → ℕ)
    (v : {v : ℕ // v ∈ Set.range (g ∘ c)}) :
    (permOptEquiv g c).symm (some v) = some ((permRangeEquiv g c).symm v) := by rfl
@[simp] theorem freePositions_comp_permOptEquiv (g : Equiv.Perm ℕ) {ℓ n : ℕ} (c : Fin ℓ → ℕ)
    (f : Fin n → Option {v : ℕ // v ∈ Set.range c}) :
    freePositions (permOptEquiv g c ∘ f) = freePositions f := by
  ext i; simp only [mem_freePositions_iff, Function.comp_apply, permOptEquiv]; cases f i <;> simp
@[simp] theorem freePositions_comp_permOptEquiv_symm (g : Equiv.Perm ℕ) {ℓ n : ℕ} (c : Fin ℓ → ℕ)
    (f : Fin n → Option {v : ℕ // v ∈ Set.range (g ∘ c)}) :
    freePositions ((permOptEquiv g c).symm ∘ f) = freePositions f := by
  ext i; simp only [mem_freePositions_iff, Function.comp_apply]; cases f i <;> simp

/-- Pushforward $g_* \mathcal{N} \in \mathrm{Str}(\mathcal{L}_{g(\bar{c})},
\mathbb{N} \setminus \{g(\bar{c})\})$ along `g : Equiv.Perm ℕ`. -/
noncomputable def permPushParam (g : Equiv.Perm ℕ) {ℓ : ℕ} (c : Fin ℓ → ℕ)
    (N' : StructureSpace (ParamLanguage L c) (ComplCarrier c)) :
    StructureSpace (ParamLanguage L (g ∘ c)) (ComplCarrier (g ∘ c)) :=
  mkRelSpace (ParamLanguage L (g ∘ c)) fun s a ↦ N'.relEval (mkParamRel s.2.1
    ((permOptEquiv g c).symm ∘ s.2.2.1)
    (by rw [freePositions_comp_permOptEquiv_symm]; exact s.2.2.2)) ((permComplEquiv g c).symm ∘ a)
@[simp, grind =] theorem relEval_permPushParam (g : Equiv.Perm ℕ) {ℓ k n : ℕ} (c : Fin ℓ → ℕ)
    (N' : StructureSpace (ParamLanguage L c) (ComplCarrier c)) (R : L.Relations n)
    (f' : Fin n → Option {v : ℕ // v ∈ Set.range (g ∘ c)})
    (hk' : (freePositions f').card = k) (a : Fin k → ComplCarrier (g ∘ c)) :
    (permPushParam g c N').relEval (mkParamRel R f' hk') a = N'.relEval (mkParamRel R
      ((permOptEquiv g c).symm ∘ f') (by rw [freePositions_comp_permOptEquiv_symm]; exact hk'))
      ((permComplEquiv g c).symm ∘ a) := relEval_mkRelSpace _ _ _ _
private lemma relEval_paramRel_congr {ℓ : ℕ} {c : Fin ℓ → ℕ}
    (N' : StructureSpace (ParamLanguage L c) (ComplCarrier c)) {n k₁ k₂ : ℕ} (R : L.Relations n)
    {f₁ f₂ : Fin n → Option {v : ℕ // v ∈ Set.range c}} (hk₁ : (freePositions f₁).card = k₁)
    (hk₂ : (freePositions f₂).card = k₂) (a₁ : Fin k₁ → ComplCarrier c)
    (a₂ : Fin k₂ → ComplCarrier c) (hf : f₁ = f₂) (hk : k₁ = k₂)
    (ha : ∀ i : Fin k₁, a₁ i = a₂ (Fin.cast hk i)) :
    N'.relEval (mkParamRel R f₁ hk₁) a₁ = N'.relEval (mkParamRel R f₂ hk₂) a₂ := by
  subst hf hk; have ha' : a₁ = a₂ := funext ha; subst ha'; rfl
private lemma permOpt_symm_eq_of_val {ℓ n : ℕ} {g : Equiv.Perm ℕ} {c₁ c₂ : Fin ℓ → ℕ}
    {f₁ : Fin n → Option {v : ℕ // v ∈ Set.range (g ∘ c₁)}}
    {f₂ : Fin n → Option {v : ℕ // v ∈ Set.range c₂}}
    (hf : ∀ i, Option.map Subtype.val (f₁ i) = Option.map Subtype.val (f₂ i))
    (g' : Fin n → Option {v : ℕ // v ∈ Set.range c₁})
    (hsome : ∀ i (v₁ : {v : ℕ // v ∈ Set.range (g ∘ c₁)}) (v₂ : {v : ℕ // v ∈ Set.range c₂}),
      f₂ i = some v₂ → v₁.1 = v₂.1 → some ((permRangeEquiv g c₁).symm v₁) = g' i)
    (hnone : ∀ i, f₂ i = none → none = g' i) : (permOptEquiv g c₁).symm ∘ f₁ = g' := by
  funext i; have hfi := hf i
  rcases h1 : f₁ i with _ | v₁ <;> rcases h2 : f₂ i with _ | v₂ <;>
    simp only [h1, h2, Option.map_none, Option.map_some, Function.comp_apply,
      permOptEquiv_symm_none, permOptEquiv_symm_some, Option.some.injEq, reduceCtorEq] at hfi ⊢
  exacts [hnone i h2, hsome i v₁ v₂ h2 hfi]

/-- `MulAction` of `Equiv.Perm ℕ` on `ParamBundle L ℓ`. -/
noncomputable instance instMulActionPermParamBundle (L : Language.{u, v}) (ℓ : ℕ) :
    MulAction (Equiv.Perm ℕ) (ParamBundle L ℓ) where
  smul g p := ⟨g ∘ p.1, permPushParam g p.1 p.2⟩
  one_smul := fun ⟨c, N'⟩ ↦ by
    change (⟨(1 : Equiv.Perm ℕ) ∘ c, permPushParam 1 c N'⟩ : ParamBundle L ℓ) = ⟨c, N'⟩
    refine paramBundle_eq_of_eq (by ext i; rfl) _ _ fun R _ f₂ _ hk₂ _ a₂ hf ha ↦ ?_
    rw [relEval_permPushParam]
    exact relEval_paramRel_congr N' R _ hk₂ _ a₂ (permOpt_symm_eq_of_val hf f₂
      (fun _ _ v₂ h2 hfi ↦ h2 ▸ congrArg some (Subtype.ext hfi)) (fun _ h2 ↦ h2.symm))
      rfl fun j ↦ Subtype.ext (ha j)
  mul_smul g h := fun ⟨c, N'⟩ ↦ by
    change (⟨(g * h : Equiv.Perm ℕ) ∘ c, permPushParam (g * h) c N'⟩ : ParamBundle L ℓ) =
      ⟨g ∘ (h ∘ c), permPushParam g (h ∘ c) (permPushParam h c N')⟩
    refine paramBundle_eq_of_eq (by ext i; rfl) _ _ fun R _ _ _ _ _ _ hf ha ↦ ?_
    rw [relEval_permPushParam, relEval_permPushParam, relEval_permPushParam]
    refine relEval_paramRel_congr N' R _ _ _ _ (permOpt_symm_eq_of_val hf _
      (fun _ v₁ v₂ h2 hfi ↦ by
        simp only [Function.comp_apply, h2, permOptEquiv_symm_some, Option.some.injEq]
        exact Subtype.ext (by change (g * h).symm v₁.1 = h.symm (g.symm v₂.1); rw [hfi]; rfl))
      (fun _ h2 ↦ by simp [h2])) rfl
      fun j ↦ Subtype.ext (congrArg (fun z ↦ h.symm (g.symm z)) (ha j))
@[simp] theorem smul_paramBundle_mk {ℓ : ℕ} (g : Equiv.Perm ℕ) (c : Fin ℓ → ℕ)
    (N' : StructureSpace (ParamLanguage L c) (ComplCarrier c)) :
    g • (⟨c, N'⟩ : ParamBundle L ℓ) = ⟨g ∘ c, permPushParam g c N'⟩ := by rfl
private lemma perm_comp_spliceTuple_inv {ℓ n k : ℕ} (g : Equiv.Perm ℕ) (c : Fin ℓ → ℕ)
    (f' : Fin n → Option {v : ℕ // v ∈ Set.range (g ∘ c)})
    (hk' : (freePositions f').card = k) (a : Fin k → ComplCarrier (g ∘ c)) :
    g.symm ∘ spliceTuple (g ∘ c) f' hk' a = spliceTuple c ((permOptEquiv g c).symm ∘ f')
      (by rw [freePositions_comp_permOptEquiv_symm]; exact hk')
      ((permComplEquiv g c).symm ∘ a) := by
  funext i; rcases hfi : f' i with _ | v
  · have hfp := freePositions_comp_permOptEquiv_symm g c f'
    have hidx : Fin.cast hk' ((freeEnum f').symm ⟨i, mem_freePositions_iff.mpr hfi⟩) =
        Fin.cast (by rw [hfp]; exact hk') ((freeEnum ((permOptEquiv g c).symm ∘ f')).symm
          ⟨i, mem_freePositions_iff.mpr (by simp [hfi])⟩) :=
      Fin.ext ((by rintro _ _ rfl _ _; rfl : ∀ (S₁ S₂ : Finset (Fin n)) (hs : S₁ = S₂)
        (h₁ : i ∈ S₁) (h₂ : i ∈ S₂), ((S₁.orderIsoOfFin rfl).symm ⟨i, h₁⟩ : ℕ) =
          ((S₂.orderIsoOfFin rfl).symm ⟨i, h₂⟩ : ℕ)) _ _ hfp.symm _ _)
    simp only [Function.comp_apply, spliceTuple, hfi, ↓reduceDIte, permOptEquiv_symm_none,
      permComplEquiv_symm_apply_val]; rw [hidx]
  · simp [spliceTuple, hfi, permRangeEquiv]
theorem smul_paramBundle_paramStructure (g : Equiv.Perm ℕ) (N : StructureSpace L ℕ) {ℓ : ℕ}
    (c : Fin ℓ → ℕ) : g • (⟨c, paramStructure N c⟩ : ParamBundle L ℓ) =
      ⟨g ∘ c, paramStructure (g • N) (g ∘ c)⟩ := by
  rw [smul_paramBundle_mk]; congr 1; ext k s a
  · rcases s with ⟨n, R, f', hk'⟩; rw [relEval_permPushParam, relEval_paramStructure,
      relEval_paramStructure, StructureSpace.relEval_smul, perm_comp_spliceTuple_inv]
  · exact PEmpty.elim s
private lemma extPerm_smul_paramBundle_mk {ℓ : ℕ} (c : Fin ℓ → ℕ)
    (σ : Equiv.Perm (ComplCarrier c))
    (S₀ : StructureSpace (ParamLanguage L c) (ComplCarrier c)) :
    extPerm c σ • (⟨c, S₀⟩ : ParamBundle L ℓ) = ⟨c, σ • S₀⟩ := by
  rw [smul_paramBundle_mk]
  refine paramBundle_eq_of_eq (funext fun i ↦ extPerm_apply_mem c σ ⟨i, rfl⟩) _ _
    fun R _ f₂ _ _ _ a₂ hf ha ↦ ?_
  rw [relEval_permPushParam, StructureSpace.relEval_smul]
  refine relEval_paramRel_congr S₀ R _ _ _ _ (permOpt_symm_eq_of_val hf f₂
    (fun _ v₁ v₂ h2 hfi ↦ h2 ▸ congrArg some (Subtype.ext <| by
      change (extPerm c σ).symm v₁.1 = v₂.1
      rw [hfi, Equiv.symm_apply_eq]; exact (extPerm_apply_mem c σ v₂.2).symm))
    (fun _ h2 ↦ h2.symm)) rfl fun j ↦ Subtype.ext ?_
  simp only [Function.comp_apply, permComplEquiv_symm_apply_val, Fin.cast_refl, id_eq]
  rw [Equiv.symm_apply_eq, ha j, extPerm_apply_notMem c σ (σ.symm (a₂ j)).2]; simp

/-- Reassembly map $\beta : W \to \mathrm{Str}(\mathcal{L}, \mathbb{N})$. -/
noncomputable def reassemble (L : Language.{u, v}) [L.IsRelational] {ℓ : ℕ} :
    ParamBundle L ℓ → StructureSpace L ℕ := fun ⟨c, N'⟩ ↦
  mkRelSpace L fun R x ↦ N'.relEval (mkParamRel R (patternOf c x) rfl) (outsideTuple c x)
@[simp, grind =] theorem relEval_reassemble_mk [L.IsRelational] {ℓ : ℕ} (c : Fin ℓ → ℕ)
    (N' : StructureSpace (ParamLanguage L c) (ComplCarrier c)) {n : ℕ} (R : L.Relations n)
    (x : Fin n → ℕ) : (reassemble L ⟨c, N'⟩).relEval R x =
      N'.relEval (mkParamRel R (patternOf c x) rfl) (outsideTuple c x) :=
  relEval_mkRelSpace _ _ _ _
theorem relEval_reassemble_spliceTuple [L.IsRelational] {ℓ n k : ℕ} (c : Fin ℓ → ℕ)
    (N' : StructureSpace (ParamLanguage L c) (ComplCarrier c)) (R : L.Relations n)
    (f : Fin n → Option {v : ℕ // v ∈ Set.range c}) (hk : (freePositions f).card = k)
    (a : Fin k → ComplCarrier c) : (reassemble L ⟨c, N'⟩).relEval R (spliceTuple c f hk a) =
      N'.relEval (mkParamRel R f hk) a := by
  rw [relEval_reassemble_mk]; exact relEval_paramRel_congr N' R _ hk _ a
    (patternOf_spliceTuple c f hk a) (by rw [patternOf_spliceTuple, hk])
    fun j ↦ by rw [outsideTuple_spliceTuple]
@[simp] theorem reassemble_paramStructure [L.IsRelational] {ℓ : ℕ} (c : Fin ℓ → ℕ)
    (N : StructureSpace L ℕ) : reassemble L ⟨c, paramStructure N c⟩ = N := by
  ext n s x; exacts [by rw [relEval_reassemble_mk, relEval_paramStructure,
    spliceTuple_patternOf_outsideTuple], isEmptyElim s]
@[simp] theorem paramStructure_reassemble [L.IsRelational] {ℓ : ℕ} (c : Fin ℓ → ℕ)
    (N' : StructureSpace (ParamLanguage L c) (ComplCarrier c)) :
    paramStructure (reassemble L ⟨c, N'⟩) c = N' := by
  ext k s a
  · rcases s with ⟨n, R, f, hk⟩; rw [relEval_paramStructure, relEval_reassemble_spliceTuple]
  · exact PEmpty.elim s
/-- On each fiber `{c} × Str(L_c, ℕ \ {c})`, reassembly gives a homeomorphism onto
`StructureSpace L ℕ` with inverse `paramStructure · c`. -/
noncomputable def fiberHomeomorph (L : Language.{u, v}) [L.IsRelational] {ℓ : ℕ}
    (c : Fin ℓ → ℕ) :
    StructureSpace (ParamLanguage L c) (ComplCarrier c) ≃ₜ StructureSpace L ℕ where
  toFun N' := reassemble L ⟨c, N'⟩; invFun N := paramStructure N c
  left_inv := paramStructure_reassemble c; right_inv := reassemble_paramStructure c
  continuous_toFun := StructureSpace.continuous_iff.mpr ⟨fun {n} R x ↦ by
      simpa [relEval_reassemble_mk] using
        StructureSpace.continuous_relEval (mkParamRel R (patternOf c x) rfl) (outsideTuple c x),
    fun f _ ↦ isEmptyElim f⟩
  continuous_invFun := continuous_paramStructure L c
@[simp] theorem fiberHomeomorph_apply [L.IsRelational] {ℓ : ℕ} (c : Fin ℓ → ℕ)
    (N' : StructureSpace (ParamLanguage L c) (ComplCarrier c)) :
    fiberHomeomorph L c N' = reassemble L ⟨c, N'⟩ := by rfl
@[simp] theorem fiberHomeomorph_symm_apply [L.IsRelational] {ℓ : ℕ} (c : Fin ℓ → ℕ)
    (N : StructureSpace L ℕ) : (fiberHomeomorph L c).symm N = paramStructure N c := by rfl
/-- **Claim 13 (`main.tex:446-471`) on `ParamBundle`:** `reassemble` is equivariant. -/
@[simp] theorem reassemble_smul [L.IsRelational] {ℓ : ℕ} (g : Equiv.Perm ℕ)
    (p : ParamBundle L ℓ) : reassemble L (g • p) = g • reassemble L p := by
  rcases p with ⟨c, N'⟩; ext n s x
  · rw [StructureSpace.relEval_smul, smul_paramBundle_mk, relEval_reassemble_mk,
      relEval_reassemble_mk, relEval_permPushParam]
    have hsp : spliceTuple c ((permOptEquiv g c).symm ∘ patternOf (g ∘ c) x)
        (by rw [freePositions_comp_permOptEquiv_symm])
        ((permComplEquiv g c).symm ∘ outsideTuple (g ∘ c) x) = g.symm ∘ x :=
      (perm_comp_spliceTuple_inv g c (patternOf (g ∘ c) x) rfl _).symm.trans
        (by rw [spliceTuple_patternOf_outsideTuple])
    have hfp : freePositions (patternOf (g ∘ c) x) =
        freePositions (patternOf c (g.symm ∘ x)) := by
      ext i; simp only [mem_freePositions_iff, patternOf_eq_none_iff, Function.comp_apply]
      exact ⟨fun hi ⟨t, ht⟩ ↦ hi ⟨t, (g.symm_apply_eq.mp ht.symm).symm⟩,
        fun hi ⟨t, ht⟩ ↦ hi ⟨t, (g.symm_apply_eq.mpr ht.symm).symm⟩⟩
    exact relEval_paramRel_congr N' s _ rfl _ (outsideTuple c (g.symm ∘ x))
      (eq_patternOf_of_spliceTuple_eq hsp) (by rw [hfp]) fun j ↦
        Subtype.ext (congrArg (fun t ↦ g.symm (x t)) (freeEnum_val_of_freePositions_eq hfp j))
  · exact isEmptyElim s

private lemma continuousSMul_paramBundle_of_isRelational (L : Language.{u, v}) [L.IsRelational]
    (ℓ : ℕ) : ContinuousSMul (Equiv.Perm ℕ) (ParamBundle L ℓ) where
  continuous_smul := continuous_iff_continuousAt.mpr fun ⟨g₀, c₀, N₀⟩ ↦ by
    change ContinuousAt (fun q : Equiv.Perm ℕ × ParamBundle L ℓ ↦ q.1 • q.2)
      (Prod.map id (ParamBundle.mk c₀) (g₀, N₀))
    rw [← ((@Topology.IsOpenEmbedding.id (Equiv.Perm ℕ) _).prodMap
      (isOpenEmbedding_paramBundleMk c₀)).continuousAt_iff]
    let c₁ : Fin ℓ → ℕ := g₀ ∘ c₀
    refine ((isOpenEmbedding_paramBundleMk c₁).continuous.comp <|
      (fiberHomeomorph L c₁).symm.continuous.comp <| continuous_smul.comp <|
        continuous_fst.prodMk ((fiberHomeomorph L c₀).continuous.comp
          continuous_snd)).continuousAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨(⋂ i : Fin ℓ, (fun g : Equiv.Perm ℕ ↦
        g (c₀ i)) ⁻¹' {c₁ i}) ×ˢ Set.univ, ((isOpen_iInter_of_finite fun i ↦
        (isOpen_discrete _).preimage (Equiv.Perm.continuous_apply (c₀ i))).prod
        isOpen_univ).mem_nhds ⟨Set.mem_iInter.mpr fun _ ↦ rfl, trivial⟩,
        fun ⟨g, N'⟩ ⟨hg, _⟩ ↦ ?_⟩)
    have h1 : g • (⟨c₀, N'⟩ : ParamBundle L ℓ) =
        ⟨c₁, (funext (Set.mem_iInter.mp hg) : g ∘ c₀ = c₁) ▸ permPushParam g c₀ N'⟩ := by
      rw [smul_paramBundle_mk]; exact (by rintro _ rfl _; rfl : ∀ {c'} (h : g ∘ c₀ = c')
        (S : StructureSpace (ParamLanguage L (g ∘ c₀)) (ComplCarrier (g ∘ c₀))),
        (⟨g ∘ c₀, S⟩ : ParamBundle L ℓ) = ⟨c', h ▸ S⟩) _ _
    change g • (⟨c₀, N'⟩ : ParamBundle L ℓ) =
      ⟨c₁, paramStructure (g • reassemble L ⟨c₀, N'⟩) c₁⟩
    rw [h1, ← reassemble_smul, h1, paramStructure_reassemble]
/-- Joint continuity of the `Equiv.Perm ℕ`-action on `ParamBundle L ℓ`. -/
noncomputable instance instContinuousSMulPermParamBundle (L : Language.{u, v}) (ℓ : ℕ) :
    ContinuousSMul (Equiv.Perm ℕ) (ParamBundle L ℓ) := by
  let Lrel : Language.{u, v} := ⟨fun _ ↦ PEmpty, L.Relations⟩
  let e : ParamBundle L ℓ ≃ₜ ParamBundle Lrel ℓ :=
    { toFun := fun p ↦ ⟨p.1, p.2⟩, invFun := fun q ↦ ⟨q.1, q.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl
      continuous_toFun := continuous_induced_rng.mpr (continuous_induced_dom :
        Continuous (paramBundleEquivSigma L ℓ))
      continuous_invFun := continuous_induced_rng.mpr (continuous_induced_dom :
        Continuous (paramBundleEquivSigma Lrel ℓ)) }
  exact ⟨(e.symm.continuous.comp <| (@continuousSMul_paramBundle_of_isRelational Lrel
    (fun _ ↦ inferInstanceAs (IsEmpty PEmpty)) ℓ).continuous_smul.comp <|
      continuous_fst.prodMk (e.continuous.comp continuous_snd)).congr fun ⟨g, p⟩ ↦ rfl⟩
/-- Each permutation `g : Equiv.Perm ℕ` acts measurably on `ParamBundle L ℓ`. -/
noncomputable instance instMeasurableConstSMulPermParamBundle (L : Language.{u, v}) (ℓ : ℕ) :
    MeasurableConstSMul (Equiv.Perm ℕ) (ParamBundle L ℓ) where
  measurable_const_smul g := measurable_of_paramBundle fun c s hs ↦
    (StructureSpace.measurable_iff.mpr ⟨fun {k} rel a ↦ by
      rcases rel with ⟨n, R, f', hk'⟩; simpa [relEval_permPushParam] using
        StructureSpace.measurable_relEval _ ((permComplEquiv g c).symm ∘ a),
      fun f _ ↦ PEmpty.elim f⟩) (measurableSet_paramBundle_iff.mp hs (g ∘ c))

/-- Orbit $Y = \mathrm{Sym}(\mathbb{N}) \cdot (\bar{b}, \mathcal{M}_{\bar{b}}) \subseteq W$. -/
noncomputable def paramOrbit (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ) :
    Set (ParamBundle L ℓ) :=
  MulAction.orbit (Equiv.Perm ℕ) (⟨b, paramStructure M b⟩ : ParamBundle L ℓ)
theorem paramOrbit_def (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ) :
    paramOrbit M b = MulAction.orbit (Equiv.Perm ℕ) (⟨b, paramStructure M b⟩ : ParamBundle L ℓ) :=
  by rfl
@[simp, grind =] theorem mem_paramOrbit_iff {M : StructureSpace L ℕ} {ℓ : ℕ} {b : Fin ℓ → ℕ}
    {p : ParamBundle L ℓ} : p ∈ paramOrbit M b ↔
      ∃ g : Equiv.Perm ℕ, g • (⟨b, paramStructure M b⟩ : ParamBundle L ℓ) = p := by
  rw [paramOrbit_def, MulAction.mem_orbit_iff]
theorem self_mem_paramOrbit (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ) :
    (⟨b, paramStructure M b⟩ : ParamBundle L ℓ) ∈ paramOrbit M b :=
  paramOrbit_def M b ▸ MulAction.mem_orbit_self _
@[grind =] theorem smul_mem_paramOrbit_iff {M : StructureSpace L ℕ} {ℓ : ℕ} {b : Fin ℓ → ℕ}
    (g : Equiv.Perm ℕ) {p : ParamBundle L ℓ} : g • p ∈ paramOrbit M b ↔ p ∈ paramOrbit M b := by
  simp only [paramOrbit_def]
  exact ⟨fun h ↦ by simpa using MulAction.mem_orbit_of_mem_orbit g⁻¹ h,
    MulAction.mem_orbit_of_mem_orbit g⟩
noncomputable instance instMulActionPermParamOrbit (M : StructureSpace L ℕ) {ℓ : ℕ}
    (b : Fin ℓ → ℕ) : MulAction (Equiv.Perm ℕ) (paramOrbit M b) where
  smul g y := ⟨g • y.1, (smul_mem_paramOrbit_iff g).mpr y.2⟩
  one_smul y := Subtype.ext (one_smul _ y.1); mul_smul g h y := Subtype.ext (mul_smul g h y.1)
@[simp, grind =] theorem coe_smul_paramOrbit (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ)
    (g : Equiv.Perm ℕ) (y : paramOrbit M b) :
    ((g • y : paramOrbit M b) : ParamBundle L ℓ) = g • (y : ParamBundle L ℓ) := by rfl
noncomputable instance instContinuousSMulPermParamOrbit (M : StructureSpace L ℕ) {ℓ : ℕ}
    (b : Fin ℓ → ℕ) : ContinuousSMul (Equiv.Perm ℕ) (paramOrbit M b) where
  continuous_smul := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_smul.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).congr
      fun ⟨g, y⟩ ↦ (coe_smul_paramOrbit M b g y).symm
noncomputable instance instMeasurableConstSMulPermParamOrbit (M : StructureSpace L ℕ) {ℓ : ℕ}
    (b : Fin ℓ → ℕ) : MeasurableConstSMul (Equiv.Perm ℕ) (paramOrbit M b) where
  measurable_const_smul g := Measurable.subtype_mk (by
    simpa [Function.comp_def, coe_smul_paramOrbit] using
      (measurable_const_smul g).comp measurable_subtype_coe)

/-- Restricted map $\beta : Y \to \mathrm{Str}(\mathcal{L}, \mathbb{N})$ on `paramOrbit M b`. -/
noncomputable def reassembleOnOrbit [L.IsRelational] (M : StructureSpace L ℕ) {ℓ : ℕ}
    (b : Fin ℓ → ℕ) : paramOrbit M b → StructureSpace L ℕ := fun y ↦ reassemble L y.1
theorem reassembleOnOrbit_def [L.IsRelational] (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ)
    (y : paramOrbit M b) : reassembleOnOrbit M b y = reassemble L y.1 := by rfl
@[simp] theorem reassembleOnOrbit_self [L.IsRelational] (M : StructureSpace L ℕ) {ℓ : ℕ}
    (b : Fin ℓ → ℕ) :
    reassembleOnOrbit M b ⟨⟨b, paramStructure M b⟩, self_mem_paramOrbit M b⟩ = M :=
  reassemble_paramStructure b M
/-- **Claim 13 (`main.tex:446-471`) on `paramOrbit`:** $\beta(g \cdot y) = g \cdot \beta(y)$. -/
@[simp] theorem reassembleOnOrbit_smul [L.IsRelational] (M : StructureSpace L ℕ) {ℓ : ℕ}
    (b : Fin ℓ → ℕ) (g : Equiv.Perm ℕ) (y : paramOrbit M b) :
    reassembleOnOrbit M b (g • y) = g • reassembleOnOrbit M b y := by
  rw [reassembleOnOrbit_def, coe_smul_paramOrbit, reassemble_smul]; rfl
/-- **Claim 14 (`\label{Claim:Isom}`, `main.tex:476-481`):** `reassemble '' paramOrbit M b =
M.isoClass`. -/
theorem image_reassemble_paramOrbit [L.IsRelational] (M : StructureSpace L ℕ) {ℓ : ℕ}
    (b : Fin ℓ → ℕ) : reassemble L (ℓ := ℓ) '' paramOrbit M b = M.isoClass := by
  ext N; rw [StructureSpace.isoClass_eq_orbit, Set.mem_image]
  refine ⟨fun ⟨p, hp, hNp⟩ ↦ ?_, fun hN ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := mem_paramOrbit_iff.mp hp
    rw [← hNp, reassemble_smul, reassemble_paramStructure]; exact MulAction.mem_orbit M g
  · obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hN
    exact ⟨g • (⟨b, paramStructure M b⟩ : ParamBundle L ℓ),
      mem_paramOrbit_iff.mpr ⟨g, rfl⟩, by rw [reassemble_smul, reassemble_paramStructure]⟩
/-- **Claim 14:**
$\mathrm{range}(\beta) = [\mathcal{M}]_{\mathrm{iso}}$. -/
theorem range_reassembleOnOrbit_eq_isoClass [L.IsRelational] (M : StructureSpace L ℕ) {ℓ : ℕ}
    (b : Fin ℓ → ℕ) : Set.range (reassembleOnOrbit M b) = M.isoClass := by
  ext N; simp only [Set.mem_range, reassembleOnOrbit_def]
  rw [← image_reassemble_paramOrbit M b, Set.mem_image]
  exact ⟨fun ⟨⟨p, hp⟩, h⟩ ↦ ⟨p, hp, h⟩, fun ⟨p, hp, h⟩ ↦ ⟨⟨p, hp⟩, h⟩⟩

/-- **Claim 15:** `paramOrbit M b` is Borel measurable in
`ParamBundle L ℓ`. -/
theorem measurableSet_paramOrbit [∀ n, Countable (L.Relations n)] (M : StructureSpace L ℕ)
    {ℓ : ℕ} (b : Fin ℓ → ℕ) : MeasurableSet (paramOrbit M b) := by
  classical rw [measurableSet_paramBundle_iff]; intro c
  by_cases hreach : ∃ g : Equiv.Perm ℕ, g ∘ b = c
  · rcases hreach with ⟨g, hgc⟩
    let S₀ : StructureSpace (ParamLanguage L c) (ComplCarrier c) := paramStructure (g • M) c
    have horb : paramOrbit M b = MulAction.orbit (Equiv.Perm ℕ) (⟨c, S₀⟩ : ParamBundle L ℓ) :=
      paramOrbit_def M b ▸ (MulAction.orbit_eq_iff.mpr <| MulAction.mem_orbit_iff.mpr
        ⟨g, by rw [smul_paramBundle_paramStructure]; subst hgc; rfl⟩).symm
    have hslice : ParamBundle.mk c ⁻¹' paramOrbit M b = S₀.isoClass := by
      rw [horb]; ext N'; rw [Set.mem_preimage, MulAction.mem_orbit_iff,
        StructureSpace.isoClass_eq_orbit, MulAction.mem_orbit_iff]
      refine ⟨fun ⟨k, hk⟩ ↦ ?_,
        fun ⟨σ, hσ⟩ ↦ hσ ▸ ⟨extPerm c σ, extPerm_smul_paramBundle_mk c σ S₀⟩⟩
      rw [← extPerm_restrictCompl c k (congrArg ParamBundle.tuple hk),
        extPerm_smul_paramBundle_mk] at hk
      exact ⟨_, eq_of_heq (ParamBundle.mk.inj hk).2⟩
    exact hslice ▸ StructureSpace.measurableSet_isoClass S₀
  · have hemp : ParamBundle.mk c ⁻¹' paramOrbit M b = ∅ := by
      ext N'; simp only [Set.mem_preimage, mem_paramOrbit_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨g, hg⟩; exact hreach ⟨g, congrArg ParamBundle.tuple hg⟩
    exact hemp ▸ MeasurableSet.empty
instance instStandardBorelSpaceParamOrbit [∀ n, Countable (L.Relations n)]
    (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ) : StandardBorelSpace (paramOrbit M b) :=
  (measurableSet_paramOrbit M b).standardBorel
@[fun_prop] theorem continuous_reassemble (L : Language.{u, v}) [L.IsRelational] {ℓ : ℕ} :
    Continuous (reassemble L (ℓ := ℓ)) :=
  (show reassemble L (ℓ := ℓ) =
      (fun q : Σ c : Fin ℓ → ℕ, StructureSpace (ParamLanguage L c) (ComplCarrier c) ↦
        reassemble L ⟨q.1, q.2⟩) ∘ paramBundleHomeomorphSigma L ℓ from funext fun ⟨_, _⟩ ↦ rfl) ▸
    (continuous_sigma_iff.mpr fun c ↦ (fiberHomeomorph L c).continuous).comp
      (paramBundleHomeomorphSigma L ℓ).continuous
@[fun_prop] theorem continuous_reassembleOnOrbit [L.IsRelational] (M : StructureSpace L ℕ)
    {ℓ : ℕ} (b : Fin ℓ → ℕ) : Continuous (reassembleOnOrbit M b) :=
  (continuous_reassemble L).comp continuous_subtype_val
@[fun_prop] theorem measurable_reassemble (L : Language.{u, v}) [L.IsRelational] {ℓ : ℕ} :
    Measurable (reassemble L (ℓ := ℓ)) :=
  measurable_of_paramBundle fun c ↦ StructureSpace.measurable_iff.mpr ⟨fun {n} R x ↦ by
    simpa [relEval_reassemble_mk] using StructureSpace.measurable_relEval
      (mkParamRel R (patternOf c x) rfl) (outsideTuple c x), fun f _ ↦ isEmptyElim f⟩
/-- **Claim 15:** Borel measurability of $\beta$ on `paramOrbit M b`. -/
@[fun_prop] theorem measurable_reassembleOnOrbit [L.IsRelational] (M : StructureSpace L ℕ)
    {ℓ : ℕ} (b : Fin ℓ → ℕ) : Measurable (reassembleOnOrbit M b) :=
  (measurable_reassemble L).comp measurable_subtype_coe

/-- Any two injective `ℓ`-tuples in `ℕ` are related by a permutation in `Equiv.Perm ℕ`. -/
theorem exists_perm_comp_eq_of_injective {ℓ : ℕ} {b c : Fin ℓ → ℕ}
    (hb : Function.Injective b) (hc : Function.Injective c) : ∃ g : Equiv.Perm ℕ, g ∘ b = c := by
  let _ := Encodable.ofCountable (ComplCarrier b); let _ := Encodable.ofCountable (ComplCarrier c)
  let _ := Denumerable.ofEncodableOfInfinite (ComplCarrier b)
  let _ := Denumerable.ofEncodableOfInfinite (ComplCarrier c)
  let eRange := (_root_.Equiv.ofInjective b hb).symm.trans (_root_.Equiv.ofInjective c hc)
  let eCompl : ↥(Set.range b)ᶜ ≃ ↥(Set.range c)ᶜ :=
    (Denumerable.eqv (ComplCarrier b)).trans (Denumerable.eqv (ComplCarrier c)).symm
  let g : Equiv.Perm ℕ := (_root_.Equiv.Set.sumCompl (Set.range b)).symm.trans
    ((_root_.Equiv.sumCongr eRange eCompl).trans (_root_.Equiv.Set.sumCompl (Set.range c)))
  refine ⟨g, funext fun i ↦ ?_⟩
  have h1 : (_root_.Equiv.Set.sumCompl (Set.range b)).symm (b i) = Sum.inl ⟨b i, ⟨i, rfl⟩⟩ :=
    (_root_.Equiv.Set.sumCompl (Set.range b)).injective (by simp)
  simp [g, h1, eRange]
theorem exists_perm_tuple_of_mem_paramOrbit {M : StructureSpace L ℕ} {ℓ : ℕ} {b : Fin ℓ → ℕ}
    (y : paramOrbit M b) : ∃ g : Equiv.Perm ℕ, g ∘ b = y.1.1 := by
  obtain ⟨g, hg⟩ := mem_paramOrbit_iff.mp y.2; exact ⟨g, congrArg ParamBundle.tuple hg⟩
theorem injective_tuple_of_mem_paramOrbit {M : StructureSpace L ℕ} {ℓ : ℕ} {b : Fin ℓ → ℕ}
    (hb : Function.Injective b) (y : paramOrbit M b) : Function.Injective y.1.1 := by
  obtain ⟨g, hg⟩ := exists_perm_tuple_of_mem_paramOrbit y; rw [← hg]; exact g.injective.comp hb
/-- When `Set.range b = algebraicCore L ℕ`, every `y : paramOrbit M b` satisfies
`Set.range y.1.1 = algebraicCore L ℕ` inside `(reassembleOnOrbit M b y).toStructure`. -/
theorem range_tuple_eq_algebraicCore_reassembleOnOrbit [L.IsRelational]
    {M : StructureSpace L ℕ} {ℓ : ℕ} {b : Fin ℓ → ℕ}
    (hb : Set.range b = @algebraicCore L ℕ M.toStructure) (y : paramOrbit M b) :
    Set.range y.1.1 = @algebraicCore L ℕ (reassembleOnOrbit M b y).toStructure := by
  obtain ⟨g, hg⟩ := mem_paramOrbit_iff.mp y.2
  have htuple : y.1.1 = g ∘ b := (congrArg ParamBundle.tuple hg).symm
  have hbeta : reassembleOnOrbit M b y = g • M := by
    rw [reassembleOnOrbit_def, ← hg, reassemble_smul, reassemble_paramStructure]
  rw [hbeta, algebraicCore_smul, ← hb, htuple, Set.range_comp]; rfl

end ParamBundleAndReassemble
end Papers.arxiv_2408_07454
