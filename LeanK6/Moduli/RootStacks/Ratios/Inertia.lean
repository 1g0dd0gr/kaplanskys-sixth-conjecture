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

public import LeanK6.Moduli.RootStacks.Ratios.CharacterRes

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9000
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
variable [Fact (2 ≤ m)] [NeZero r] {X : Section (roots m r) S}

def inertia (p : X ⟶ X) (k : Index m) : rootsOfUnity r S.unop :=
  character ((classifyAt m r S).map p) k

theorem inertia_ext {p q : X ⟶ X} (h : ∀ k, inertia p k = inertia q k) : p = q := by
  let : (classifyAt m r S).IsEquivalence := classifies (.mk (op S))
  exact (classifyAt m r S).map_injective (character_ext h)

theorem inertia_id (X : Section (roots m r) S) (k : Index m) : inertia (𝟙 X) k = 1 := by
  apply Subtype.ext
  exact (congrArg (fun u => globalScalar u k) ((bundle m r S).map_id X)).trans (global_id _ _)

theorem inertia_comp (p q : X ⟶ X) (k : Index m) :
    inertia (p ≫ q) k = inertia p k * inertia q k := by
  apply Subtype.ext
  exact (congrArg (fun u => globalScalar u k) ((bundle m r S).map_comp p q)).trans
    (global_comp _ _ _)

theorem inertia_pull (p : X ⟶ X) (k : Index m) (f : T ⟶ S) :
    Units.map f.unop.hom.toMonoidHom (inertia p k).val = (inertia (p.restrict f) k).val := by
  exact character_square (naturalAt m r f) p k

theorem inertia_here (p : X ⟶ X) (k : Index m) (h : X.domain (𝟙 S)) :
    (inertia p k).val = localScale (p.app (𝟙 S) h h) k := by
  apply Units.ext
  exact congrArg Units.val ((global_res ((classifyAt m r S).map p).right k (𝟙 S) h).trans
    (classify_scalar p _ h h k))

theorem inertia_res (p : X ⟶ X) (k : Index m) (f : T ⟶ S) (h : X.domain f) :
    Units.map f.unop.hom.toMonoidHom (inertia p k).val = localScale (p.app f h h) k :=
  (inertia_pull p k f).trans (inertia_here (p.restrict f) k h)

theorem inertia_eq {P : Sieve S} (h : P ∈ etaleTopology S) (p : X ⟶ X)
    (k : Index m) (u : S.unopˣ)
    (e : ∀ {T : Site} (f : T ⟶ S) (_ : P f),
      Units.map f.unop.hom.toMonoidHom (inertia p k).val = Units.map f.unop.hom.toMonoidHom u) :
    (inertia p k).val = u :=
  Units.ext (Frame.Transport.unique_scalar h _ _ fun f hf => congrArg Units.val (e f hf))

end Line

end LeanK6.Divisibility.RootAlgebra.Ratios
end
