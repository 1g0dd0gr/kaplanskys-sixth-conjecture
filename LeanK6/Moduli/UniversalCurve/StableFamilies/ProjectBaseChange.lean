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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.ProjectBaseChangeMap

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


namespace Models
open Universal ProjectiveLine FamilyOf

variable {S X T Y : Site} {m : ℕ} (hm : 2 ≤ m) (d : Data m S.unop) (D : Distance m)
variable (v : X ⟶ S) (t : space T ⟶ curve hm (imageOf d v)) (a : T ⟶ X) (w : PLine T.unop)

private theorem pair_eq (b : Y ⟶ X) (z z' : PLine Y.unop) :
    (ofPair b z).val = (ofPair b z').val ↔ z = z' :=
  ⟨fun e => (ofPair b).injective (Subtype.ext e),fun e => congrArg (fun r => (ofPair b r).val) e⟩

private theorem projection_local (f : Y ⟶ T)
    (p : Data.Curve (imageOf (imageOf d v) (f ≫ a)))
    (e : send f ≫ t = FamilyOf.raw hm (imageOf d v) (f ≫ a) p) :
    send f ≫ t ≫ projectTo hm (imageOf d v) D.ne = send f ≫ (ofPair a w).val ↔
      send f ≫ (t ≫ baseChange hm d v) ≫ projectTo hm d D.ne =
        send f ≫ (ofPair (a ≫ v) w).val := by
  have l : send f ≫ (ofPair a w).val = (ofPair (f ≫ a) (PLine.map f.unop.hom.toRingHom w)).val :=
    congrArg Subtype.val (ofPair_pull a w f)
  have r : send f ≫ (ofPair (a ≫ v) w).val =
      (ofPair ((f ≫ a) ≫ v) (PLine.map f.unop.hom.toRingHom w)).val := by
    rw [Category.assoc]
    exact congrArg Subtype.val (ofPair_pull (a ≫ v) w f)
  rw [l,r,← Category.assoc,← Category.assoc (send f) (t ≫ _),
    ← Category.assoc (send f) t,e,baseChange_raw,project_at,project_at,pair_eq,pair_eq]

theorem project_base_change :
    t ≫ projectTo hm (imageOf d v) D.ne = (ofPair a w).val ↔
      (t ≫ baseChange hm d v) ≫ projectTo hm d D.ne = (ofPair (a ≫ v) w).val ∧
        t ≫ π hm (imageOf d v) = send a := by
  have compare (h : t ≫ π hm (imageOf d v) = send a) :
      t ≫ projectTo hm (imageOf d v) D.ne = (ofPair a w).val ↔
        (t ≫ baseChange hm d v) ≫ projectTo hm d D.ne = (ofPair (a ≫ v) w).val := by
    obtain ⟨P,k,loc⟩ := locally hm (imageOf d v) a ⟨t,h⟩
    constructor
    · intro e
      apply Models.separated k
      intro Y f hf
      obtain ⟨p,l⟩ := loc f hf
      exact (projection_local hm d D v t a w f p (congrArg Subtype.val l)).mp
        (congrArg (send f ≫ ·) e)
    intro e
    apply Models.separated k
    intro Y f hf
    obtain ⟨p,l⟩ := loc f hf
    exact (projection_local hm d D v t a w f p (congrArg Subtype.val l)).mpr
      (congrArg (send f ≫ ·) e)
  constructor
  · intro e
    have b : t ≫ π hm (imageOf d v) = send a := by
      rw [← project_base hm (imageOf d v) D.ne,← Category.assoc,e]
      exact (ofPair a w).property
    exact ⟨(compare b).mp e,b⟩
  exact fun h => (compare h.2).mpr h.1

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
