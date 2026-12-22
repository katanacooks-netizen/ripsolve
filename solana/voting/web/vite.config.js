import { defineConfig } from 'vite';
// relative paths, so that the built site works in any folder of any static host
export default defineConfig({ base: './', build: { target: 'es2022', chunkSizeWarningLimit: 700 } });
