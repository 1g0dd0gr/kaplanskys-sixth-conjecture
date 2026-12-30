/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
module

public import LeanK6.Rigidity.Cohomology.Components
public import LeanK6.Rigidity.Cohomology.Resolution
public import LeanK6.Rigidity.Cohomology.Boundary

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
§4.6, line 824. The normal-crossing chart calculation as a complex
in the category of abelian sheaves. The finite power cover gives a
flabby resolution. Removing the deepest stratum, applying direct
image and taking the smart truncation gives the second complex.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits
open TopologicalSpace Opposite

namespace LeanK6.PeriodMaps.Sphere.Geo.Derived

open SNC
open scoped Classical

universe u v
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 65000
set_option synthInstance.maxSize 1100
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false

variable (J : Type) [Fintype J] [Nonempty J] (r : ℕ) [NeZero r]
  (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : Type u} [AddCommGroup V] [Module ℂ V]
  {I : Type v} (D : Atlas.Charts (Poly J true × F) (V ≃ₗ[ℂ] V) I)
  (x : Poly J true × F) (T : Gauge D (tangentPower J r) x)

local notation "Y₀" => Poly J false × F

/-- Ambient finite-cover cochains. -/
def ambientPresheaf (n : ℕ) : (Opens Y₀)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (localDegree J r F D x T (U.unop : Set Y₀) n)
  map f := AddCommGrpCat.ofHom (restrictDegree J r F D x T f.unop.le n).toAddMonoidHom
  map_id _ := AddCommGrpCat.ext (degree_self J r F D x T)
  map_comp f g := AddCommGrpCat.ext (fun a => (trans_degree J r F D x T g.unop.le f.unop.le a).symm)

def ambientTerm (n : ℕ) : Sh Y₀ where
  obj := ambientPresheaf J r F D x T n
  property := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (X := TopCat.of Y₀)
      (ambientPresheaf J r F D x T n)).mpr
    intro L U s h
    have cov : ((iSup U : Opens Y₀) : Set Y₀) = ⋃ l, (U l : Set Y₀) := Opens.coe_iSup U
    exact degree_sheaf J r F D x T (fun l => U l) cov (fun l => le_iSup U l)
      (fun l => (U l).isOpen) s h

theorem ambient_flabby (n : ℕ) : Flabby (ambientTerm J r F D x T n) := by
  intro U O h
  exact degree_flabby J r F D x T h n

def ambientDiff (n : ℕ) : ambientTerm J r F D x T n ⟶ ambientTerm J r F D x T (n+1) :=
  components _ _ (fun U => AddCommGrpCat.ofHom (diff J r F D x T U n).toAddMonoidHom)
    (fun h a => natural_degree J r F D x T h a)

theorem ambient_complex (n : ℕ) :
    ambientDiff J r F D x T n ≫ ambientDiff J r F D x T (n+1) = 0 :=
  comp_zero_of_components _ _ (fun _ => complex_degree J r F D x T)

theorem ambient_positive (n : ℕ) :
    (ShortComplex.mk _ _ (ambient_complex J r F D x T n)).Exact := by
  apply exact_of_local
  intro U a e y hy
  obtain ⟨W, ho, hw, h, b, hb⟩ := degree_local J r F D x T U.isOpen hy a e
  exact ⟨⟨W, ho⟩, hw, h, b, hb⟩

/-- Smart truncation at degree `card J - 1` after deleting the center.
The degree at the bound consists of cycles, even for a single branch. -/
def delignePresheaf (n : ℕ) : (Opens Y₀)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of ↥(truncation J r F D x T (U.unop : Set Y₀) n)
  map f := AddCommGrpCat.ofHom (truncRestrict J r F D x T f.unop.le n).toAddMonoidHom
  map_id _ := AddCommGrpCat.ext (fun a => Subtype.ext (degree_self J r F D x T a.val))
  map_comp f g := AddCommGrpCat.ext (fun a => Subtype.ext
    (trans_degree J r F D x T (side J F g.unop.le) (side J F f.unop.le) a.val).symm)

def deligneTerm (n : ℕ) : Sh Y₀ where
  obj := delignePresheaf J r F D x T n
  property := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (X := TopCat.of Y₀)
      (delignePresheaf J r F D x T n)).mpr
    intro L U s h
    have cov : ((iSup U : Opens Y₀) : Set Y₀) = ⋃ l, (U l : Set Y₀) := Opens.coe_iSup U
    exact trunc_sheaf J r F D x T (fun l => U l) cov (fun l => le_iSup U l)
      (fun l => (U l).isOpen) s h

def deligneDiff (n : ℕ) : deligneTerm J r F D x T n ⟶ deligneTerm J r F D x T (n+1) :=
  components _ _ (fun U => AddCommGrpCat.ofHom (truncDiff J r F D x T U n).toAddMonoidHom)
    (fun h a => trunc_natural J r F D x T h a)

theorem deligne_complex (n : ℕ) :
    deligneDiff J r F D x T n ≫ deligneDiff J r F D x T (n+1) = 0 :=
  comp_zero_of_components _ _ (fun _ => truncComplex J r F D x T)

def deligne : CochainComplex (Sh Y₀) ℕ :=
  CochainComplex.of (deligneTerm J r F D x T) (deligneDiff J r F D x T)
    (deligne_complex J r F D x T)

theorem deligne_positive (n : ℕ) :
    (ShortComplex.mk _ _ (deligne_complex J r F D x T n)).Exact := by
  apply exact_of_local
  intro U a e y hy
  obtain ⟨W, ho, hw, h, b, hb⟩ := stalk_positive J r F D x T U U.isOpen y hy n a e
  exact ⟨⟨W, ho⟩, hw, h, b, hb⟩

end LeanK6.PeriodMaps.Sphere.Geo.Derived
