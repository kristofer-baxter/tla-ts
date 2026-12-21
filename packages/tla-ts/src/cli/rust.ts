import { spawnSync } from "node:child_process";
import { resolve } from "node:path";
import { EXIT_STATUS } from "../exit-codes";
import { fileSystem } from "../file-system";
import { createDefaults, type TlcArguments } from "./tlc-arguments";

const RUST_EXTENSION = /\.tsx?$/i;
const INVARIANT_VIOLATION = /^Error: Invariant .+ is violated\./m;
const SKIPPED_WARNING = /^Warning: skipped /m;
const RUST_ALLOWED_FIELDS: ReadonlySet<string> = new Set<keyof TlcArguments>([
  "specs",
  "isRust",
  "dfidDepth",
  "workers",
]);

const isDefaultValue = (value: unknown, defaultValue: unknown): boolean => {
  if (value === defaultValue) return true;
  if (Array.isArray(value) && Array.isArray(defaultValue)) {
    return (
      value.length === defaultValue.length &&
      value.every((innerItem, index) => innerItem === defaultValue[index])
    );
  }
  return false;
};

const isRustCompatible = (path: string, parsed: TlcArguments): boolean => {
  if (!parsed.isRust || !RUST_EXTENSION.test(path)) return false;
  const defaultEntries = new Map<string, unknown>(Object.entries(createDefaults()));
  for (const [field, value] of Object.entries(parsed)) {
    if (RUST_ALLOWED_FIELDS.has(field)) continue;
    if (!isDefaultValue(value, defaultEntries.get(field))) return false;
  }
  return true;
};

const findRustBinary = (): string | undefined => {
  const configured = process.env.TLA_TS_RUST_BIN;
  if (configured !== undefined) {
    return configured !== "" && fileSystem.existsSync(configured) ? configured : undefined;
  }
  for (const candidate of [
    resolve(import.meta.dirname, "../../../target/release/tla-rs"),
    resolve(import.meta.dirname, "../../../../target/release/tla-rs"),
  ]) {
    if (fileSystem.existsSync(candidate)) return candidate;
  }
  return undefined;
};

const buildRustArguments = (path: string, parsed: TlcArguments): string[] => {
  const forwarded: string[] = [];
  if (parsed.dfidDepth !== undefined) forwarded.push("-dfid", String(parsed.dfidDepth));
  if (parsed.workers !== undefined) forwarded.push("-workers", String(parsed.workers));
  forwarded.push(path);
  return forwarded;
};

export const runRustFastPath = (path: string, parsed: TlcArguments): number | undefined => {
  if (!isRustCompatible(path, parsed)) return undefined;
  const binary = findRustBinary();
  if (binary === undefined) return undefined;
  const result = spawnSync(binary, buildRustArguments(path, parsed), { encoding: "utf8" });
  if (result.error !== undefined || result.status === null) return undefined;
  const stdout = result.stdout ?? "";
  const stderr = result.stderr ?? "";
  if (
    result.status === EXIT_STATUS.safetyViolation ||
    (result.status !== 0 && INVARIANT_VIOLATION.test(stderr))
  ) {
    if (stdout !== "") process.stdout.write(stdout);
    if (stderr !== "") process.stderr.write(stderr);
    return EXIT_STATUS.safetyViolation;
  }
  if (result.status === EXIT_STATUS.success && !SKIPPED_WARNING.test(stderr)) {
    if (stdout !== "") process.stdout.write(stdout);
    if (stderr !== "") process.stderr.write(stderr);
    return EXIT_STATUS.success;
  }
  return undefined;
};
