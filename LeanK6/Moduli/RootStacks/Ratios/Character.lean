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

public import LeanK6.Moduli.RootStacks.Ratios.Canonical

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 45000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory Opposite Bicategory Algebraic.Fibered RootComparison.Etale

variable {m r : ℕ} {S T U V : Site}


namespace Line

variable {L : Bundle m S} (p : L ⟶ L) (k : Index m)

theorem scalar_res (f : T ⟶ S) (h : L.domain f) (g : U ⟶ T) :
    Units.map g.unop.hom.toMonoidHom (scalar p f h h k) =
      scalar p (g ≫ f) (L.domain.downward_closed h g) (L.domain.downward_closed h g) k := by
  apply mul_right_cancel (b := scale (L.change f h g) k)
  exact (scalar_change p f h h g k).trans (mul_comm _ _)

theorem descends : ∃ z : S.unopˣ, ∀ {T : Site} (f : T ⟶ S) (h : L.domain f),
    Units.map f.unop.hom.toMonoidHom z = scalar p f h h k :=
  Frame.Transport.glue_unit L.cover (fun f h => scalar p f h h k) (scalar_res p k)

def globalScalar : S.unopˣ := (descends p k).choose

theorem global_res (f : T ⟶ S) (h : L.domain f) :
    Units.map f.unop.hom.toMonoidHom (globalScalar p k) = scalar p f h h k :=
  (descends p k).choose_spec f h

theorem global_id (L : Bundle m S) (k : Index m) : globalScalar (𝟙 L) k = 1 := by
  apply Units.ext
  apply Frame.Transport.unique_scalar L.cover
  intro T f h
  exact congrArg Units.val ((global_res (𝟙 L) k f h).trans (map_one (Units.map f.unop.hom.toMonoidHom)).symm)

theorem global_comp (q : L ⟶ L) : globalScalar (p ≫ q) k = globalScalar p k * globalScalar q k := by
  apply Units.ext
  apply Frame.Transport.unique_scalar L.cover
  intro T f h
  apply congrArg (@Units.val T.unop _) (a₂:=Units.map f.unop.hom.toMonoidHom _)
    (a₁:=Units.map f.unop.hom.toMonoidHom _)
  rw [global_res _ _ _ h,scalar_comp p q f h h h,map_mul,global_res _ _ _ h,global_res _ _ _ h]

theorem global_ext {p q : L ⟶ L} (e : ∀ k, globalScalar p k = globalScalar q k) : p = q := by
  apply scalar_ext
  intro T f h _ k
  exact (global_res p k f h).symm.trans ((congrArg (Units.map f.unop.hom.toMonoidHom)
    (e k)).trans (global_res q k f h))

variable [Fact (2 ≤ m)] [NeZero r]
variable {Z : Roots m r S}

theorem power_id (a : Z ⟶ Z) : (power m r S).map a.right = 𝟙 _ := by
  apply (cancel_epi Z.hom).mp
  rw [← a.w,show a.left = 𝟙 _ from Subsingleton.elim _ _,CategoryTheory.Functor.map_id,
    Category.id_comp,Category.comp_id]

theorem global_power (a : Z ⟶ Z) (k : Index m) : globalScalar a.right k ^ r = 1 := by
  apply Units.ext
  apply Frame.Transport.unique_scalar Z.right.cover
  intro T f h
  have e : Units.map f.unop.hom.toMonoidHom (globalScalar a.right k ^ r) =
      Units.map f.unop.hom.toMonoidHom 1 := by
    rw [map_pow,global_res _ _ _ h,← tensor_scalar, power_id, map_one]
    rfl
  exact congrArg Units.val e

def character (a : Z ⟶ Z) (k : Index m) : rootsOfUnity r S.unop :=
  ⟨globalScalar a.right k,(mem_rootsOfUnity _ _).mpr (global_power a k)⟩

theorem character_ext {a b : Z ⟶ Z} (e : ∀ k, character a k = character b k) : a = b :=
  CommaMorphism.ext (Subsingleton.elim _ _) (global_ext fun k => congrArg Subtype.val (e k))

end Line

end LeanK6.Divisibility.RootAlgebra.Ratios
end
