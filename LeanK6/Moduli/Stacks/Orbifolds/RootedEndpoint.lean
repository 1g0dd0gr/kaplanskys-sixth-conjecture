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

public import LeanK6.Moduli.Stacks.Orbifolds.RootedPaths

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps

namespace LeanK6.Divisibility.Orbifold

universe u v w z

open Harmonic Spheres Moduli
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable

variable {m r : ℕ} [NeZero r]

theorem root_endpoint_injective (hm : 2 ≤ m) (p : Labelled m r) (y : Stable m r) :
    Function.Injective (rootEndpoint p (y := y)) := by
  have : SimplyConnectedSpace (Labelled m r) := labelled_simply_connected hm
  intro γ δ h
  let c : Path.Homotopic.Quotient p (rootEndpoint p γ) :=
    Labelled.isCoveringMap.liftPathQuotient γ ⟨p,rfl⟩
  let d : Path.Homotopic.Quotient p (rootEndpoint p δ) :=
    Labelled.isCoveringMap.liftPathQuotient δ ⟨p,rfl⟩
  have e : c = d.cast rfl h := Subsingleton.elim _ _
  have ec : c.map (rootForget m r) = γ.cast rfl (root_endpoint p γ) :=
    Labelled.isCoveringMap.map_liftPathQuotient γ ⟨p,rfl⟩
  have ed : d.map (rootForget m r) = δ.cast rfl (root_endpoint p δ) :=
    Labelled.isCoveringMap.map_liftPathQuotient δ ⟨p,rfl⟩
  rw [e,Path.Homotopic.Quotient.map_cast,ed,Path.Homotopic.Quotient.cast_cast] at ec
  have eq := congrArg (fun a : Path.Homotopic.Quotient p.proj (rootEndpoint p γ).proj =>
    a.cast rfl (root_endpoint p γ).symm) ec
  simpa only [Path.Homotopic.Quotient.cast_cast,Path.Homotopic.Quotient.cast_rfl_rfl] using eq.symm

theorem root_path_cast {x y y' : Stable m r} (g : Gauge m r)
    (γ : Path.Homotopic.Quotient x (rotate g y)) (h : y' = rotate g y) :
    rootSegment (γ.cast rfl h) ≫ rootJump g h.symm = rootSegment γ ≫ rootJump g rfl := by
  subst y'
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]

theorem root_path_class (hm : 2 ≤ m) (p q : Labelled m r) (g : Gauge m r)
    (γ : Path.Homotopic.Quotient p.proj (rotate g q.proj)) :
    turns m r (root_paths hm p q (rootSegment γ ≫ rootJump g rfl)) = g ∧
    root_paths hm p q (rootSegment γ ≫ rootJump g rfl) • q = rootEndpoint p γ := by
  let s := rootEndpoint p γ
  have hs : s.proj = rotate g q.proj := root_endpoint p γ
  let δ : Path.Homotopic.Quotient p s := Labelled.isCoveringMap.liftPathQuotient γ ⟨p,rfl⟩
  have e : δ.map (rootForget m r) = γ.cast rfl hs :=
    Labelled.isCoveringMap.map_liftPathQuotient γ ⟨p,rfl⟩
  rw [← root_path_cast g γ hs,← e,root_paths_comp hm p s q,root_segment_one,one_mul]
  exact root_jump_lift hm s q g _

theorem root_path_class_iff (hm : 2 ≤ m) (p q : Labelled m r) (g : Gauge m r)
    (γ : Path.Homotopic.Quotient p.proj (rotate g q.proj)) (t : Twisted m r) :
    root_paths hm p q (rootSegment γ ≫ rootJump g rfl) = t ↔
      turns m r t = g ∧ t • q = rootEndpoint p γ := by
  have h := root_path_class hm p q g γ
  exact ⟨fun e => e ▸ h,fun e => lift_unique (h.1.trans e.1.symm) (h.2.trans e.2.symm)⟩

def rootWalk (x y : Stable m r) := Σ g : Gauge m r, Path.Homotopic.Quotient x (rotate g y)

def rootRead (x y : Stable m r) (a : rootWalk x y) : rootPoint x ⟶ rootPoint y :=
  rootSegment a.2 ≫ rootJump a.1 rfl

theorem root_read_injective (hm : 2 ≤ m) (x y : Stable m r) :
    Function.Injective (rootRead x y) := by
  obtain ⟨p,rfl⟩ := labelled_surj x
  obtain ⟨q,rfl⟩ := labelled_surj y
  rintro ⟨g,γ⟩ ⟨h,δ⟩ e
  have a := root_path_class hm p q g γ
  have b := root_path_class hm p q h δ
  change rootSegment γ ≫ rootJump g rfl = rootSegment δ ≫ rootJump h rfl at e
  rw [e] at a
  have k := a.1.symm.trans b.1
  subst h
  exact congrArg (Sigma.mk g) (root_endpoint_injective hm p _ (a.2.symm.trans b.2))

theorem root_read_surjective (hm : 2 ≤ m) (x y : Stable m r) :
    Function.Surjective (rootRead x y) := by
  have : SimplyConnectedSpace (Labelled m r) := labelled_simply_connected hm
  obtain ⟨p,rfl⟩ := labelled_surj x
  obtain ⟨q,rfl⟩ := labelled_surj y
  intro u
  let t := root_paths hm p q u
  let δ : Path.Homotopic.Quotient p (t • q) := ⟦PathConnectedSpace.somePath p (t • q)⟧
  let γ := (δ.map (rootForget m r)).cast rfl (rotate_turns t q)
  refine ⟨⟨turns m r t,γ⟩,(root_paths hm p q).injective ?_⟩
  apply (root_path_class_iff hm p q (turns m r t) γ t).mpr
  refine ⟨rfl,?_⟩
  have e : δ.map (rootForget m r) = γ.cast rfl (rotate_turns t q).symm := by
    unfold γ
    rw [Path.Homotopic.Quotient.cast_cast,Path.Homotopic.Quotient.cast_rfl_rfl]
  have eq := Labelled.isCoveringMap.monodromy_eq_of_map_eq (γ := γ) (ex := ⟨p,rfl⟩)
    (ey := ⟨t • q,(rotate_turns t q).symm⟩) δ e
  exact congrArg Subtype.val eq.symm

def root_normalization (hm : 2 ≤ m) (x y : Stable m r) :
    (Σ g : Gauge m r, Path.Homotopic.Quotient x (rotate g y)) ≃ (rootPoint x ⟶ rootPoint y) :=
  Equiv.ofBijective (rootRead x y) ⟨root_read_injective hm x y,root_read_surjective hm x y⟩

theorem root_normalization_apply (hm : 2 ≤ m) (x y : Stable m r) (g : Gauge m r)
    (γ : Path.Homotopic.Quotient x (rotate g y)) :
    root_normalization hm x y ⟨g,γ⟩ = rootSegment γ ≫ rootJump g rfl := rfl

end LeanK6.Divisibility.Orbifold
end
