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

public import LeanK6.LinkInvariants.IsotopyDiagrams.Full
public import LeanK6.LinkInvariants.Framing.Forget

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Movies
open CategoryTheory LeanK6.Statements.Links
open Braiding (Row strand flatten)
open scoped Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 7500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7000
variable {C : Type} {a b c d u v w x y z : Row C}

theorem kinkR_true (s : Bool) (i : C) :
    (𝟙 (strand i true) ⊛ cup (i,true)) ≫
      (crossing s (i,true) (i,true) ⊛ 𝟙 (strand i false)) ≫
      (𝟙 (strand i true) ⊛ cap (i,false)) = 𝟙 (strand i true) := by
  erw [above s (i,false) (i,true),pad_left_assoc,hook,snake' (i,false)]
  rfl

theorem kinkL_true (i : C) :
    (cup (i,false) ⊛ 𝟙 (strand i true)) ≫
      (𝟙 (strand i false) ⊛ crossing true (i,true) (i,true)) ≫
      (cap (i,true) ⊛ 𝟙 (strand i true)) = 𝟙 (strand i true) := by
  erw [← above false (i,true) (i,true),pad_right_assoc,hook',snake (i,true)]

theorem kinkR_false (s : Bool) (i : C) :
    (𝟙 (strand i false) ⊛ cup (i,false)) ≫
      (crossing s (i,false) (i,false) ⊛ 𝟙 (strand i true)) ≫
      (𝟙 (strand i false) ⊛ cap (i,true)) = 𝟙 (strand i false) := by
  erw [above s (i,true) (i,false),pad_left_assoc,hook',snake' (i,true)]
  rfl

theorem kinkL_false (i : C) :
    (cup (i,true) ⊛ 𝟙 (strand i false)) ≫
      (𝟙 (strand i true) ⊛ crossing true (i,false) (i,false)) ≫
      (cap (i,false) ⊛ 𝟙 (strand i false)) = 𝟙 (strand i false) := by
  erw [← above false (i,false) (i,false),pad_right_assoc,hook,snake (i,false)]

theorem right_kink (i : C) (o : Bool) :
    read (Tangle.curlR (.strand i o)) = 𝟙 (strand i o) := by
  unfold Tangle.curlR
  simp only [read]
  erw [Category.id_comp,Category.comp_id,Category.comp_id,Category.comp_id,Category.assoc]
  cases o
  · exact kinkR_false true i
  exact kinkR_true true i

theorem left_kink (i : C) (o : Bool) :
    read (Tangle.curlL (.strand i o)) = 𝟙 (strand i o) := by
  unfold Tangle.curlL
  simp only [read]
  erw [Category.id_comp,Category.comp_id,Category.comp_id,Category.comp_id,Category.assoc]
  cases o
  · exact kinkL_false i
  exact kinkL_true i

theorem inverse_kink (i : C) (o : Bool) :
    read (Framing.inverseCurl (.strand i o)) = 𝟙 (strand i o) := by
  unfold Framing.inverseCurl
  simp only [read]
  erw [Category.id_comp,Category.comp_id,Category.comp_id,Category.comp_id,Category.assoc]
  cases o
  · exact kinkR_false false i
  exact kinkR_true false i


end LeanK6.Divisibility.Movies
end

