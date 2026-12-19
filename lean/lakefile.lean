import Lake
open Lake DSL

package dallInternallyPerfect where
  leanOptions := #[
    ⟨`warningAsError, true⟩
  ]

@[default_target]
lean_lib DallInternallyPerfect where
  roots := #[`DallInternallyPerfect]

lean_lib AuditAxioms where
  roots := #[`AuditAxioms]
