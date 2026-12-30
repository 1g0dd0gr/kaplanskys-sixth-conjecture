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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.LocalEquations
public import LeanK6.Moduli.UniversalCurve.StableFamilies.Projected

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory Opposite Algebraic.Fibered


namespace Models.Socle

open AlgebraicGeometry Windows CategoryTheory.Limits

variable {m : ℕ} {X : Site} [IsLocalRing X.unop] (hm : 2 ≤ m) (d : Data m X.unop)

theorem fits_at (T : Tree m)
    (k : (FamilyOf.base hm d).left (IsLocalRing.closedPoint X.unop) ∈
      Set.range (baseChart T).left) : d.Fits T := by
  have := base_open T
  obtain ⟨w,e⟩ := factor_open (baseChart T) (FamilyOf.base hm d) (by
    rintro _ ⟨y,rfl⟩
    exact ((IsLocalRing.specializes_closedPoint (R:=X.unop) y).map
      (FamilyOf.base hm d).left.continuous).mem_open (baseChart T).left.isOpenMap.isOpen_range k)
  obtain ⟨g,rfl⟩ := send_surjective w
  have r : ((raw T).push g.unop.hom.toRingHom).Rel d := by
    apply (global_iff (S:=X)).mp
    change entry T g = _
    rw [← classify_baseChart hm,e,FamilyOf.base,Equiv.apply_symm_apply]
  exact ((fits T).push _).transfer r

theorem cover (x : (FamilyOf.curve hm d).left)
    (hx : (FamilyOf.π hm d).left x = IsLocalRing.closedPoint X.unop) :
    ∃ (T : Tree m) (h : d.Fits T) (q : Slot T),
      x ∈ Set.range (RelativeChart.ι hm h q).left := by
  let y := (FamilyOf.total hm d).left x
  obtain ⟨⟨T,q⟩,z,e⟩ := (Window.atlas hm).jointly ((Window.schemeIso hm).inv y)
  have k : (Window.onto hm q).left z = y := by
    change (Window.schemeIso hm).hom (((Window.atlas hm).into ⟨T,q⟩).left z) = y
    rw [e]
    exact congrArg (fun f : (C m).left ⟶ (C m).left => f y) (Window.schemeIso hm).inv_hom_id
  have h : d.Fits T := by
    apply fits_at hm d T
    apply Window.projected_sub hm q
    refine ⟨z,?_⟩
    rw [Scheme.Hom.comp_apply,k,← hx]
    exact congrArg (fun f : FamilyOf.curve hm d ⟶ M m => f.left x)
      (Pull.square hm (FamilyOf.base hm d)).symm
  obtain ⟨w,l,_⟩ := Scheme.exists_preimage_of_isPullback
    ((RelativeChart.cartesian hm h q).map (Over.forget _)) x z k.symm
  exact ⟨T,h,q,w,l⟩

end Models.Socle

end LeanK6.Divisibility.RootAlgebra.Ratios
end
