# Zero-Flux Energy Law

A `sorry`-free Lean 4 proof of the 3D periodic Navier–Stokes kinetic energy balance, proving convective, pressure, and viscous flux cancellations from periodicity and Fubini swaps using standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Repository Structure

```text
zero-flux-energy-law/
├── lakefile.lean
├── lean-toolchain
├── README.md
└── NavierStokesSelfContained/
    └── Basic.lean
```

## Key Theorems (`NavierStokesSelfContained`)

- `coord_integral_partialDeriv_eq_zero`: 1D fundamental-theorem-of-calculus endpoint cancellation along periodic coordinate slices (`CompPeriodicAxis`).
- `iterated_deriv_zero_z`, `iterated_deriv_zero_y`, `iterated_deriv_zero_x`: Vanishing of iterated `[0, 1]^3` partial-derivative integrals via coordinatewise periodicity and Fubini slice swaps.
- `periodic_divergence_theorem_3d`: Vanishing of `iteratedCubeIntegral (realDiv F)` for 3D coordinatewise-periodic vector fields.
- `pressure_flux_identity_of_div_zero`: Pointwise divergence-form identity `u · ∇p = ∇ · (p u)` for divergence-free velocity fields.
- `viscous_component_dir_identity`: Pointwise product-rule decomposition `u_i ∂_j^2 u_i = ∂_j(u_i ∂_j u_i) - (∂_j u_i)^2`.
- `iterated_cube_navier_stokes_energy_theorem`: **Zero-Flux Energy Law** — integrated kinetic energy rate identity on `[0, 1]^3` balancing rate of change against viscous dissipation and forcing work.

## Axiom Audit

Every audited declaration in `NavierStokesSelfContained` depends exclusively on Lean's three standard axioms with zero `sorryAx` dependencies:

```text
[propext, Classical.choice, Quot.sound]
```

## Scope

This repository formally verifies the **Zero-Flux Energy Law** (the 3D periodic Navier–Stokes kinetic energy balance identity) under explicit differentiability, slice-integrability, and Fubini-swap hypotheses. It does not claim a proof of global existence, uniqueness, or regularity for 3D Navier–Stokes.

## Build

```bash
lake update
lake build
```
